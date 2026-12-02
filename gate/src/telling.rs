//! Telling rules (system spec 11.1): rules about how the world is told, not about the world. No formal check reads prose,
//! so there are two layers, labelled differently. The mechanical layer (`checked`) searches artifacts for forbidden
//! phrases and establishes only that the text does not contain them; the judgement layer (`attested`) records a
//! reviewer's verdict on each rule for one artifact.
use crate::canon::{Canon, Telling, TellingVerdict};
use crate::pipeline::World;
use crate::store::ArtifactText;
use crate::text::quoted;
use serde_json::{json, Value};

/// The words of a text (spec 11.1): maximal runs of letters and digits, lowercased, each with the line it starts on.
/// Anything else (spaces, line breaks, apostrophes, hyphens, punctuation) only separates words, so `Corin's` holds the
/// word `corin` and `Corinth` does not.
fn words(s: &str) -> Vec<(String, usize)> {
    let mut out = vec![];
    for (k, line) in s.lines().enumerate() {
        for w in line.split(|c: char| !c.is_alphanumeric()).filter(|w| !w.is_empty()) {
            out.push((w.to_lowercase(), k + 1));
        }
    }
    out
}

/// Where a phrase occurs in a text: the lines on which each occurrence starts and ends. A phrase matches where its words
/// occur consecutively, across line breaks and any punctuation, without regard to case.
fn occurrences(text: &[(String, usize)], phrase: &str) -> Vec<(usize, usize)> {
    let p: Vec<String> = words(phrase).into_iter().map(|w| w.0).collect();
    if p.is_empty() || text.len() < p.len() {
        return vec![];
    }
    (0..=text.len() - p.len())
        .filter(|&i| p.iter().enumerate().all(|(k, w)| text[i + k].0 == *w))
        .map(|i| (text[i].1, text[i + p.len() - 1].1))
        .collect()
}

/// Whether a text contains a phrase, matched on words (spec 11.1).
pub fn contains_phrase(text: &str, phrase: &str) -> bool {
    !occurrences(&words(text), phrase).is_empty()
}

/// Every occurrence of a forbidden phrase of one of the rules in the given artifacts: (artifact path, line number where it
/// starts, rule, phrase, the lines it spans).
pub fn hits(rules: &[&Telling], texts: &[ArtifactText]) -> Vec<(String, usize, String, String, String)> {
    let mut out = vec![];
    for (path, text) in texts.iter().filter_map(|(p, t)| Some((p, t.as_ref()?))) {
        let ws = words(text);
        let lines: Vec<&str> = text.lines().collect();
        for t in rules {
            for p in &t.forbid {
                for (from, to) in occurrences(&ws, p) {
                    let quoted: Vec<&str> = lines[from - 1..to].iter().map(|l| l.trim()).collect();
                    out.push((path.clone(), from, t.name.clone(), p.clone(), quoted.join(" ")));
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// What a phrase comparison does not see (spec 11.1), said where its result is.
pub const LIMIT: &str = "a forbidden phrase is compared with the artifact's text as both are encoded: the same word in another Unicode normal form, with look-alike letters, or with invisible characters inside it is not found";

/// Why the mechanical layer cannot check some of the given artifacts (spec 11.1): they are not UTF-8 text, and some rule
/// has phrases to look for. What could not be read is never called checked.
pub fn unread(rules: &[&Telling], texts: &[ArtifactText]) -> Vec<String> {
    let names: Vec<&str> = rules.iter().filter(|t| !t.forbid.is_empty()).map(|t| t.name.as_str()).collect();
    if names.is_empty() {
        return vec![];
    }
    let unread = texts.iter().filter(|(_, t)| t.is_none());
    unread
        .map(|(p, _)| {
            format!(
                "artifact {p} is not UTF-8 text, so the forbidden phrases of {} cannot be looked for in it: save it as UTF-8",
                names.join(", ")
            )
        })
        .collect()
}

/// Whether a reviewer may overrule a `broken` verdict (spec 11.2): a steward or the owner.
pub fn overrules(reviewer: &str) -> bool {
    reviewer == "owner" || reviewer.starts_with("steward:")
}

/// The verdict in force for each (entry, artifact, rule): the latest recorded, except that a `broken` verdict stands
/// until a steward or the owner records another one (spec 11.2); another reviewer's verdict does not clear it. (An entry
/// that is superseded is out of view, which ends its verdicts too.)
pub fn latest_verdicts(canon: &Canon) -> Vec<&TellingVerdict> {
    let mut out: Vec<&TellingVerdict> = vec![];
    for v in &canon.verdicts {
        let same = |x: &&TellingVerdict| x.entry == v.entry && x.artifact == v.artifact && x.rule == v.rule;
        if out.iter().any(|x| same(x) && x.verdict == "broken") && v.verdict != "broken" && !overrules(&v.reviewer) {
            continue;
        }
        out.retain(|x| !same(x));
        out.push(v);
    }
    out
}

/// Why entries other than `me` are stale under the telling rules in force: an artifact contains a forbidden phrase, or a
/// reviewer attested that it breaks a rule.
pub fn stale_reasons(canon: &Canon, me: u32) -> Vec<(u32, String)> {
    let rules = canon.tellings_in_force();
    let mut out = vec![];
    if rules.is_empty() {
        return out;
    }
    for (&o, texts) in canon.texts.range(..me) {
        if !canon.status(o).in_view() {
            continue;
        }
        out.extend(unread(&rules, texts).into_iter().map(|m| (o, m)));
        for (path, line, rule, phrase, text) in hits(&rules, texts) {
            out.push((
                o,
                format!("telling rule {rule}: artifact {path} line {line} contains {} (checked): {}", quoted(&phrase), quoted(&text)),
            ));
        }
    }
    for v in latest_verdicts(canon) {
        if v.verdict == "broken" && v.entry < me && canon.status(v.entry).in_view() && rules.iter().any(|t| t.name == v.rule) {
            out.push((
                v.entry,
                format!("telling rule {}: artifact {} attested broken by {}: {}", v.rule, v.artifact, v.reviewer, quoted(&v.quote)),
            ));
        }
    }
    out.sort();
    out.dedup();
    out
}

/// `loreproof telling WORLD`: the telling rules in force, with the verdicts recorded on them.
pub fn list(world: &World) -> (String, Value) {
    let canon = &world.canon;
    let rules = canon.tellings_in_force();
    let mut s = String::new();
    let mut out = vec![];
    for t in &rules {
        let by = canon.entry(t.owner);
        s += &format!("{}: {}    [entry {} line {}, by {}]\n", t.name, quoted(&t.text), t.owner, t.line, by.author);
        for p in &t.forbid {
            s += &format!("  forbids {} in every artifact (checked mechanically at submission)\n", quoted(p));
        }
        let vs: Vec<&TellingVerdict> = latest_verdicts(canon).into_iter().filter(|v| v.rule == t.name).collect();
        for v in &vs {
            let q = if v.quote.is_empty() { String::new() } else { format!(": {}", quoted(&v.quote)) };
            s += &format!("  entry {} {}: {} (attested by {}){q}\n", v.entry, v.artifact, v.verdict, v.reviewer);
        }
        out.push(json!({"rule": t.name, "text": t.text, "forbid": t.forbid, "entry": t.owner, "line": t.line, "verdicts": vs}));
    }
    if rules.is_empty() {
        s += "no telling rules\n";
    }
    s += "a forbidden phrase is checked: it says only that the text does not contain the phrase; whether an artifact honours a rule's meaning is attested by a reviewer (attest --telling)\n";
    (s, json!({"telling": out}))
}

/// Parses an `attest --telling` file: one `RULE: upheld`, `RULE: broken "quoted sentence"` or `RULE: not applicable`
/// line per telling rule in force; checks each quotation against the artifact.
pub fn parse_verdicts(text: &str, rules: &[&Telling], artifact: &str) -> Result<Vec<(String, String, String)>, String> {
    let mut out: Vec<(String, String, String)> = vec![];
    for (k, l) in text.lines().enumerate() {
        let l = l.trim();
        if l.is_empty() || l.starts_with('%') || l.starts_with('#') {
            continue;
        }
        let at = format!("line {}", k + 1);
        let (rule, rest) = l.split_once(':').ok_or(format!("{at}: expected 'RULE: upheld | broken \"QUOTE\" | not applicable'"))?;
        let (rule, rest) = (rule.trim(), rest.trim());
        if !rules.iter().any(|t| t.name == rule) {
            return Err(format!("{at}: {rule} is not a telling rule in force"));
        }
        if out.iter().any(|x| x.0 == rule) {
            return Err(format!("{at}: {rule} is judged twice"));
        }
        let (verdict, quote) = if rest == "upheld" || rest == "not applicable" {
            (rest.to_string(), String::new())
        } else if let Some(q) = rest.strip_prefix("broken") {
            let q = q.trim();
            let q = q.strip_prefix('"').and_then(|x| x.strip_suffix('"')).ok_or(format!("{at}: broken needs the sentence quoted"))?;
            if q.trim().is_empty() {
                return Err(format!("{at}: broken needs the sentence quoted"));
            }
            if !contains_phrase(artifact, q) {
                return Err(format!("{at}: the quotation does not occur in the artifact"));
            }
            ("broken".to_string(), q.to_string())
        } else {
            return Err(format!("{at}: the verdict is upheld, broken \"QUOTE\" or not applicable"));
        };
        out.push((rule.to_string(), verdict, quote));
    }
    if let Some(t) = rules.iter().find(|t| !out.iter().any(|x| x.0 == t.name)) {
        return Err(format!("no verdict for the telling rule {}: every rule in force is judged", t.name));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn phrases_match_on_word_boundaries_ignoring_case() {
        assert!(contains_phrase("They rang the Bell of  Ommer, at last.", "bell of ommer"));
        assert!(!contains_phrase("The bellows of Ommer", "bell of ommer"));
        assert!(!contains_phrase("Ommerbell", "ommer"));
        assert!(contains_phrase("\"Corin!\" she cried", "corin"));
        assert!(!contains_phrase("anything", "  "));
    }
}
