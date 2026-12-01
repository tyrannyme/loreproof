"""Seeded Loreproof views with typed fragments and isolated defects."""

from dataclasses import dataclass

from ref_lpk import MAX_INT, MIN_INT


@dataclass(frozen=True)
class Input:
    lore: tuple[str, ...]
    witness: tuple[str, ...] | None
    proof: tuple[str, ...] | None = None
    defect: str | None = None
    missing_view: bool = False
    line_ending: str = "\n"
    choices: tuple[str, ...] | None = None
    dump: bool = True
    offset_boundary: bool = False


def sample_view(rng, size, *, defects=True):
    count = rng.randint(2, max(2, size))
    people = [f"p{i}" for i in range(count)]
    places = [f"l{i}" for i in range(rng.randint(2, max(2, size // 2)))]
    low = rng.randrange(-4, 5)
    high = low + rng.randrange(1, 4)
    tick = rng.randrange(-5, 5)
    gap = rng.randrange(-2, 3)
    chosen = rng.sample(people, 2)
    marking = rng.choice(("sealed", "undecided", "unknowable"))
    lore = [
        "sort person.", "sort place.",
        *(f"entity {person}:person." for person in people),
        *(f"entity {place}:place." for place in places),
        f"unknown ?who:person in {{{','.join(chosen)}}} {marking}.",
        f"unknown ?other:person in {{{','.join(people)}}}.",
        f"unknown ?amount:int in [{low},{high}].",
        f"unknown ?other_amount:int in [{low},{high}].",
        f"unknown ?t:time in [{tick},{tick + 3}].",
        f"unknown ?end:time in [{tick},{tick + 5}].",
        "pred edge(person,person).", "pred path(person,person).",
        "pred site(person,place,time,int) guarded.", "pred score(int).",
        "pred deny(person,place).", "pred safe(person).", "pred alert(person).",
        "pred any().", "pred ticked(time,time).", "pred in_order().",
        "pred alone(person).", "pred tagged(person).",
        "closed deny(_,_).", "closed edge(_,_).",
        f"site(?who,{rng.choice(places)},?t,?amount).",
        f"site(?other,{rng.choice(places)},?end,?other_amount).",
        "score(?amount).", "score(?other_amount).", "ticked(?t,?end).",
        f"before(?t,?end,{gap}).",
        f"before({tick - 2},?t,{rng.randrange(3)}).",
        f"before(?end,{tick + 7},{rng.randrange(3)}).",
        f"before({tick},{tick + 2},{rng.randrange(3)}).",
    ]
    if rng.random() < 0.25:
        lore.append("before(?t,?end,?amount).")
    if rng.random() < 0.15:
        lore.append("sort token.")
        lore.append("entity marker:token.")
        lore.append("pred tag(token,person).")
        lore.append(f"tag(marker,{rng.choice(people)}).")
        lore.append("tagged(X) :- tag(_,X).")
    else:
        lore.append("tagged(X) :- site(X,_,_,_).")
    for _ in range(rng.randint(0, count * 2)):
        lore.append(f"edge({rng.choice(people)},{rng.choice(people)}).")
    for _ in range(rng.randint(0, count)):
        name = rng.choice([*people, "?who", "?other"])
        lore.append(f"site({name},{rng.choice(places)},{rng.choice(['?t', '?end', str(tick)])},{rng.randint(low, high)}).")
    for _ in range(rng.randint(0, count // 2)):
        lore.append(f"deny({rng.choice(people)},{rng.choice(places)}).")
    if rng.random() < 0.8:
        place = rng.choice(places)
        lore.extend([
            f"deny(?who,{place}).",
            "pred member(person).",
            *(f"member({person})." for person in people),
            f"constraint available(X) :- member(X), not deny(X,{place}).",
        ])
        if rng.random() < 0.25:
            lore.append(f"deny(?other,{rng.choice(places)}).")
        if rng.random() < 0.35:
            lore.extend([
                "pred blocked().", "pred shared().", "pred ready().",
                "shared() :- member(_), not blocked().",
                "ready() :- shared(), shared().",
                *(f"constraint fanout{i}(X) :- member(X), ready(), shared()."
                  for i in range(rng.randint(2, 4))),
            ])

    extreme = rng.choice([MIN_INT, MIN_INT + 1, MAX_INT - 1, MAX_INT, -11, 0, 25])
    comparator = rng.choice(["=", "!=", "<", "<=", ">", ">="])
    lore.extend([
        f"score({extreme}).",
        "path(X,Y) :- edge(X,Y).",
        rng.choice([
            "path(X,Z) :- path(X,Y), edge(Y,Z).",
            "path(X,Z) :- edge(X,Y), path(Y,Z).",
            "path(X,Z) :- path(X,Y), path(Y,Z).",
        ]),
        "safe(X) :- site(X,_,_,_), not deny(X,_).",
        "alone(X) :- safe(X), not path(X,_).",
        "alert(X) :- site(X,L,_,_), not safe(X), deny(X,L).",
        "any() :- alert(_).",
        f"in_order() :- ticked(A,B), A {'+ ' + str(gap) if gap >= 0 else '- ' + str(-gap)} <= B.",
        f"constraint size_limit(X,N) :- site(X,_,T,N), N - N + T {comparator} ?t.",
        f"constraint names(X,Y) :- path(X,Y), X {rng.choice(['<', '>=', '!=', '='])} Y.",
        "constraint denied() :- any(), not alone(_).",
        "constraint wanted() :- site(?who,_,_,_), not deny(?who,_), ?who != ?other.",
        f"constraint bounds() :- score(N), N {comparator} {extreme}, N - N = 0.",
    ])
    if rng.random() < 0.5:
        lore.append(rng.choice([
            "constraint extras(X) :- tagged(X), not edge(_,X).",
            "constraint extras(Y) :- path(X,Y), not edge(X,Y), path(Y,_).",
            "constraint extras() :- not deny(_,_), 0 = 0.",
            "constraint extras() :- not deny(?who,_), ?amount >= ?other_amount.",
        ]))
    assignments = {
        "?who": rng.choice(chosen), "?other": rng.choice(people),
        "?amount": rng.randint(low, high), "?other_amount": rng.randint(low, high),
        "?t": rng.randint(tick, tick + 3), "?end": rng.randint(tick, tick + 5),
    }
    if rng.random() < 0.5:
        person = rng.choice(people)
        offset = rng.randint(1, 8)
        assignments["?negative"] = rng.choice([-offset - 1, -offset])
        lore.extend([
            f"unknown ?negative:int in [-{offset + 1},-{offset}].",
            "pred negative(int,int).", "pred unmatched(int,int).", "pred marked(int).",
            f"negative(?negative,-{offset}).",
            f"closed unmatched(-{offset},_).",
            f"marked(-{offset}) :- not unmatched(N,-{offset}), negative(N,-{offset}),"
            f" -{offset} + N <= -{offset} + 0.",
            f"constraint negative_terms() :- marked(-{offset}), not unmatched(?negative,-{offset}),"
            f" ?negative <= -{offset}, -{offset} = -{offset}.",
            f"constraint entity_constant(X) :- tagged(X), X {comparator} {person}.",
            f"constraint entity_unknown() :- ?who {comparator} {person}.",
            f"constraint repeated() :- marked(-{offset}), not unmatched(-{offset + 1},_),"
            f" marked(-{offset}), not unmatched(-{offset + 1},_).",
        ])

    choice_values = {}
    if rng.random() < 0.65:
        lore.extend([
            f"choice ?pick:person in {{{','.join(chosen)}}}.",
            f"choice ?weight:int in [{low},{high}].",
            f"choice ?turn:time in [{tick},{tick + 2}].",
            f"site(?pick,{rng.choice(places)},?turn,?weight).",
            "score(?weight).",
            f"before(?turn,{tick + 2},?weight).",
            "constraint chosen_site() :- site(?pick,_,?turn,?weight), not deny(?pick,_), ?weight > ?amount.",
        ])
        choice_values = {"?pick": rng.choice(chosen), "?weight": rng.randint(low, high),
                         "?turn": rng.randint(tick, tick + 2)}
        lore.extend([
            "pred branch(person).", "pred route(person,person).", "pred stranded(person).",
            "branch(?pick).", "closed branch(_).",
            "route(X,Y) :- branch(X), path(X,Y), not deny(Y,_).",
            "route(X,Z) :- route(X,Y), path(Y,Z), not deny(Z,_).",
            "stranded(X) :- branch(X), not route(X,_), not path(X,X).",
            "constraint blocked_route(X) :- stranded(X), ?weight > ?amount.",
        ])
        # Some views reach enumeration's end. The other views still have
        # their original constraints and may stop at a reachable violation.
        if rng.random() < 0.45:
            lore = [line for line in lore if not line.startswith(("constraint ", "before("))]
        mode = rng.randrange(10)
        if mode < 2:
            lore.append("unreachable no_branch(X) :- branch(X).")
        elif mode < 8:
            lore.append(rng.choice([
                f"unreachable too_early() :- ?turn = {tick}.",
                f"unreachable wrong_branch(X) :- branch(X), X = {chosen[0]}.",
            ]))
            if rng.random() < 0.5:
                lore.append(rng.choice([
                    "unreachable no_route(X) :- stranded(X), ?weight < ?amount.",
                    "unreachable denied_route(X) :- route(X,?other), not deny(?other,_), ?weight = ?amount.",
                ]))
    elif rng.random() < 0.25:
        lore.append("unreachable ignored() :- score(_).")
    offset_boundary = False
    named = chosen[0]
    if rng.random() < 0.55:
        person = chosen[0]
        alias = f"z_{person}"
        aliases = [alias]
        lore.extend([f"entity {alias}:person.", f"same {alias} = {person}."])
        if rng.random() < 0.7:
            alias = f"zz_{person}"
            lore.extend([f"entity {alias}:person.", f"same {alias} = {aliases[0]}."])
            aliases.append(alias)
        lore = [line.replace("{" + person + ",", "{" + person + "," + alias + ",")
                if line.startswith(("unknown ?who:", "choice ?pick:")) else line for line in lore]
        lore.extend([f"closed deny({rng.choice(aliases)},_).", f"edge({alias},{chosen[1]})."])
        named = rng.choice(aliases)
        assignments["?who"] = rng.choice(aliases)
        if choice_values:
            choice_values["?pick"] = rng.choice(aliases)

    if rng.random() < 0.65:
        offset = rng.randint(1, 5)
        amount = f"?amount + {offset}"
        other = f"?other_amount - {offset}"
        lore.extend([
            "pred adjusted(int,int).", f"adjusted({amount},{other}).",
            f"before(?t - {offset},?end + {offset},?amount - {offset}).",
            f"constraint offset_hit() :- adjusted({amount},_), not adjusted(_,{amount}).",
            "pred signal(person,time,time).", "pred barred_time(person,time).", "pred shifted_safe(person,time).",
            f"signal({named},?t-1,?end+1).", f"barred_time({chosen[0]},?t+1).", f"closed barred_time({named},_).",
            f"before(?t-{offset},?end+{offset},0).",
            f"shifted_safe(X,A) :- signal(X,A,B), not barred_time(X,A), A - B <= {2 * offset - 2}.",
        ])
        if choice_values:
            lore.extend([
                f"adjusted(?weight + {offset},?weight - {offset}).",
                f"unreachable offset_skip() :- adjusted({amount},?weight - {offset}),"
                f" not adjusted(_,?weight + {offset}), ?weight = {high}.",
            ])
        if rng.random() < 0.12:
            offset_boundary = True
            top = rng.random() < 0.5
            start = MAX_INT - 1 if top else MIN_INT
            end = start + 1
            direction = "+" if top else "-"
            symbol = "choice" if choice_values and rng.random() < 0.5 else "unknown"
            (choice_values if symbol == "choice" else assignments)["?limit"] = rng.randint(start, end)
            lore.extend([f"{symbol} ?limit:int in [{start},{end}].", "pred bound(int)."])
            lore.append(rng.choice([
                f"bound(?limit {direction} 1).",
                f"constraint bound_hit() :- bound(?limit {direction} 1).",
                f"unreachable bound_skip() :- not bound(?limit {direction} 1).",
            ]))

    choice_file = choice_values.copy() if choice_values and rng.random() < 0.4 else None
    extra_choices = []
    defect = None
    if defects and not offset_boundary and rng.random() < 0.14:
        defects_to_sample = [
            ("parse", ["pred broken(int).", "broken(1)"]),
            ("parse", ["unknown ?broken:person in {}."]),
            ("parse", ["pred proof()."]),
            ("parse", ["% comment\rwith a bare carriage return"]),
            ("name", ["missing_predicate()."]),
            ("type", ["pred broken(int).", "broken()."]),
            ("type", ["unknown ?broken:int in [1,-1]."]),
            ("type", ["unknown ?broken:person in {p0,p0}."]),
            ("type", ["constraint broken(N,N) :- score(N)."]),
            ("unsafe", ["pred broken(int).", "broken(X) :- 0=0."]),
            ("unstratified", ["pred broken().", "broken() :- not broken()."]),
            ("overflow", [f"constraint broken() :- {MAX_INT} + 1 > 0."]),
            ("overflow", [f"constraint broken() :- not score({extreme}), 0 = 1, score({extreme}), {MAX_INT} + 1 > 0."]),
            ("overflow", [f"score({MAX_INT + 1})."]),
            ("witness", []),
            ("io", []),
            ("parse", ["pred undecided()."]),
            ("parse", ["pred unknowable()."]),
            ("parse", ["unknown ?choice:int in [0,1]."]),
            ("parse", ["unknown ?broken:int in [0,1] sealed unknowable."]),
            ("parse", ["choice ?broken:int in [0,1] undecided."]),
            ("parse", ["choice ?broken:person in {}."]),
            ("type", ["choice ?broken:int in [1,0]."]),
            ("type", ["choice ?broken:place in {p0}."]),
            ("type", ["choice ?broken:person in {p0,p0}."]),
            ("name", ["choice ?broken:person in {missing}."]),
            ("name", ["choice ?broken:missing in {p0}."]),
            ("overflow", [f"choice ?broken:int in [0,{MAX_INT + 1}]."]),
            ("name", [f"choice ?amount:int in [{low},{high}]."]),
            ("name", ["unreachable path() :- path(_,_)."]),
            ("type", ["unreachable broken() :- score(p0)."]),
            ("unsafe", ["unreachable broken(X) :- not deny(X,_)."]),
            ("name", ["same p0 = no_such_entity."]),
            ("type", ["same p0 = l0."]),
            ("type", ["deny(?who + 1,l0)."]),
            ("parse", ["unknown ?bad:int in [?amount + 1,2]."]),
            ("parse", ["score(?amount + -1)."]),
        ]
        if choice_values:
            defects_to_sample.extend([
                ("witness_choice", []), ("choice_missing", []), ("choice_domain", []),
                ("choice_unknown", []), ("choice_duplicate", []),
                ("choice_parse", []), ("choice_overflow", []),
                ("resource", ["choice ?huge:int in [0,1000000]."]),
            ])
        code, bad = rng.choice(defects_to_sample)
        defect = code
        lore.extend(bad)
        if code == "witness":
            name = rng.choice(list(assignments))
            if rng.random() < 0.5:
                del assignments[name]
            else:
                assignments[name] = "no_such_entity" if name in {"?who", "?other"} else MAX_INT
        elif code == "witness_choice":
            assignments["?pick"] = choice_values["?pick"]
            defect = "witness"
        elif code.startswith("choice_"):
            defect = "witness"
            choice_file = choice_values.copy()
            if code == "choice_missing":
                del choice_file["?pick"]
            elif code == "choice_domain":
                choice_file["?weight"] = high + 1
            elif code == "choice_unknown":
                choice_file["?who"] = assignments["?who"]
            elif code == "choice_duplicate":
                extra_choices.append(f"?weight={choice_values['?weight']}.")
            elif code == "choice_parse":
                choice_file["?pick"] = "_"
                defect = "parse"
            else:
                choice_file["?weight"] = MAX_INT + 1
                defect = "overflow"
        elif code == "resource":
            choice_file = None
    rng.shuffle(lore)
    witness = [f"{name}={value}." for name, value in assignments.items()]
    rng.shuffle(witness)
    choices = None
    if choice_file is not None:
        choices = [*(f"{name}={value}." for name, value in choice_file.items()), *extra_choices]
        rng.shuffle(choices)
    line_ending = "\r\n" if rng.random() < 0.1 else "\n"
    return Input(tuple(lore), tuple(witness), defect=defect, missing_view=defect == "io",
                 line_ending=line_ending, choices=None if choices is None else tuple(choices),
                 dump=choices is not None or not choice_values, offset_boundary=offset_boundary)
