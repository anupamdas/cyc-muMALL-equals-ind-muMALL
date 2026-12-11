/* Text notation for cyclic proof equations. Only parsing happens here. */
(function (host) {
  "use strict";
  const binary = new Map(Object.entries({
    "*": ["tensor", 30], "⊗": ["tensor", 30], tensor: ["tensor", 30],
    "|": ["par", 30], "⅋": ["par", 30], par: ["par", 30],
    "+": ["plus", 20], "⊕": ["plus", 20], plus: ["plus", 20], "&": ["with", 20], with: ["with", 20]
  }));
  const rules = {
    ax: ["ax", 0], cut: ["cut", 2], ex: ["ex", 1], par: ["par", 1], tensor: ["tensor", 2],
    plusL: ["plusL", 1], plusR: ["plusR", 1], with: ["with", 2], one: ["one", 0],
    bot: ["bot", 1], top: ["top", 0], mu: ["mu", 1], nu: ["nu", 1]
  };
  const units = { "0": "zero", zero: "zero", "1": "one", one: "one", top: "top", "⊤": "top", bot: "bot", "⊥": "bot" };
  const id = /^[A-Za-z_][A-Za-z0-9_']*$/;
  const has = (obj, k) => Object.prototype.hasOwnProperty.call(obj, k);

  class InputError extends Error {
    constructor(line, column, detail) {
      super("Line " + line + ", column " + column + ": " + detail);
      this.line = line;
      this.column = column;
    }
  }

  function tokenize(source, line) {
    const pattern = /\s+|\|-|[A-Za-z_][A-Za-z0-9_']*|[0-9]+|[μν⊢⊥⊤⊕⊗⅋~¬()\[\]&,.:=*+|]/gyu;
    const tokens = [];
    let start = 0;
    while (start < source.length) {
      const m = pattern.exec(source);
      if (!m) throw new InputError(line, start + 1, "unexpected character “" + source[start] + "”.");
      if (!/^\s/.test(m[0])) tokens.push({ value: m[0], column: start + 1 });
      start = pattern.lastIndex;
    }
    tokens.push({ value: "", column: source.length + 1 });
    return tokens;
  }

  function parseDocument(source) {
    const names = [], atomIds = new Map(), identifiers = new Map(), pending = [];
    let selectedRoot = null;
    const lines = source.split(/\r?\n/);
    for (let lineIndex = 0; lineIndex < lines.length; lineIndex++) {
      const line = lineIndex + 1;
      const content = lines[lineIndex].replace(/#.*$/, "");
      if (!content.trim()) continue;
      const tokens = tokenize(content, line);
      let pos = 0;
      const value = () => tokens[pos].value;
      const take = () => tokens[pos++].value;
      const fail = (msg, column = tokens[pos].column) => { throw new InputError(line, column, msg); };
      const eat = (x) => { if (value() === x) { take(); return true; } return false; };
      const need = (x) => { if (!eat(x)) fail("expected “" + x + "”."); };
      const identifier = (what) => { if (!id.test(value())) fail("expected " + what + "."); return take(); };
      const natural = () => {
        if (!/^\d+$/.test(value())) fail("expected a non-negative integer.");
        const column = tokens[pos].column, n = Number(take());
        if (!Number.isSafeInteger(n) || n > 0x3fffffff) fail("integer exceeds the supported range.", column);
        return n;
      };
      function atom(name, positive) {
        if (!atomIds.has(name)) { atomIds.set(name, names.length); names.push(name); }
        return ["atom", atomIds.get(name), positive];
      }
      function primary(bound) {
        const t = value();
        if (eat("(")) { const f = formula(bound); need(")"); return f; }
        if (t === "nu" || t === "mu" || t === "ν" || t === "μ") {
          take();
          const x = identifier("an uppercase binder name");
          if (!/^[A-Z]/.test(x)) fail("binder names start with an uppercase letter.", tokens[pos - 1].column);
          need(".");
          return [t === "nu" || t === "ν" ? "nu" : "mu", formula([x, ...bound])];
        }
        if (eat("~") || eat("¬")) {
          const c = tokens[pos].column, name = identifier("an atom after negation");
          if (!/^[a-z]/.test(name) || has(units, name) || binary.has(name) || name === "mu" || name === "nu")
            fail("negation applies to a lowercase atom.", c);
          return atom(name, false);
        }
        if (has(units, t)) { take(); return [units[t]]; }
        if (/^[A-Z]/.test(t)) {
          const n = bound.indexOf(t);
          if (n < 0) fail("unbound variable “" + t + "”.");
          take(); return ["var", n];
        }
        if (/^[a-z]/.test(t) && id.test(t) && !binary.has(t)) { take(); return atom(t, true); }
        fail("expected a formula.");
      }
      function formula(bound = [], min = 0) {
        let a = primary(bound);
        while (binary.has(value()) && binary.get(value())[1] >= min) {
          const [op, precedence] = binary.get(take());
          a = [op, a, formula(bound, precedence + 1)];
        }
        return a;
      }
      const first = identifier("an equation name or root directive");
      if (first === "root" && value() !== ":") {
        if (selectedRoot !== null) fail("only one root directive is allowed.");
        selectedRoot = { name: identifier("the root equation name"), line, column: tokens[pos - 1].column };
        if (value()) fail("unexpected text after the root directive.");
        continue;
      }
      if (identifiers.has(first)) fail("equation “" + first + "” is declared twice.", tokens[0].column);
      need(":");
      if (!(eat("|-") || eat("⊢"))) fail("expected the turnstile “|-” or “⊢”.");
      const seq = [];
      if (value() !== "=") { seq.push(formula()); while (eat(",")) seq.push(formula()); }
      need("=");
      const ruleColumn = tokens[pos].column;
      const label = identifier("a rule name");
      if (!has(rules, label)) fail("unknown cyclic rule “" + label + "”.", ruleColumn);
      const [tag, arity] = rules[label], rule = [tag];
      if (tag === "tensor" || tag === "ex" || tag === "cut") {
        need("["); rule.push(natural());
        if (tag === "cut") { need(","); rule.push(formula()); }
        need("]");
      }
      const refs = [];
      if (arity > 0 || value() === "(") {
        need("(");
        for (let i = 0; i < arity; i++) {
          if (i) need(",");
          const column = tokens[pos].column;
          refs.push({name: identifier("a premise equation name"), line, column});
        }
        need(")");
      }
      if (value()) fail("unexpected text after the rule.");
      identifiers.set(first, pending.length);
      pending.push({ name: first, seq, rule, refs });
    }
    if (!pending.length) throw new InputError(1, 1, "enter at least one equation.");
    const resolve = ref => {
      if (!identifiers.has(ref.name)) throw new InputError(ref.line, ref.column, "unknown equation “" + ref.name + "”.");
      return identifiers.get(ref.name);
    };
    const root = selectedRoot === null ? 0 : resolve(selectedRoot);
    return { nodes: pending.map(n => ({seq: n.seq, rule: n.rule, refs: n.refs.map(resolve)})),
      root, labels: pending.map(n => n.name), atoms: names };
  }

  const twoClockEquations = `q0 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = mu(q1)
q1 : |- (mu X. (X & X)) & (mu X. (X & X)), (nu X. X), (nu X. X) = with(q2,q7)
q2 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[0](q3)
q3 : |- (nu X. X), (mu X. (X & X)), (nu X. X) = nu(q4)
q4 : |- (nu X. X), (mu X. (X & X)), (nu X. X) = ex[0](q5)
q5 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[1](q6)
q6 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[1](q0)
q7 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[1](q8)
q8 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[0](q9)
q9 : |- (nu X. X), (mu X. (X & X)), (nu X. X) = nu(q10)
q10 : |- (nu X. X), (mu X. (X & X)), (nu X. X) = ex[0](q11)
q11 : |- (mu X. (X & X)), (nu X. X), (nu X. X) = ex[1](q0)`;

  const examples = [
    {name:"Branching ν-cycle", source:"s : |- nu X. (1 & X) = nu(t)\nt : |- 1 & (nu X. (1 & X)) = with(u, s)\nu : |- 1 = one"},
    {name:"Atomic coinvariant", source:"s : |- nu X. (a & X), ~a = nu(t)\nt : |- a & (nu X. (a & X)), ~a = with(base, s)\nbase : |- a, ~a = ax"},
    {name:"Two clocks", source:twoClockEquations},
    {name:"Single ν-loop", source:"s : |- nu X. X = nu(s)"},
    {name:"Tensor of two identities", source:"s : |- a * b, ~a, ~b = tensor[1](p, q)\np : |- a, ~a = ax\nq : |- b, ~b = ax"},
    {name:"Cut on a ν-cycle", source:"s : |- nu X. X = nu(k)\nk : |- nu X. X = cut[1,bot](body,u)\nbody : |- bot, nu X. X = bot(s)\nu : |- 1 = one"},
    {name:"Non-progressing μ-loop", source:"s : |- mu X. X = mu(s)"}
  ];
  host.MuSyntax = { parseDocument, InputError, examples };
  if (typeof module === "object" && module.exports) module.exports = host.MuSyntax;
})(globalThis);
