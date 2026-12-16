# graphpaths

A small Lean 4 library about walks in directed graphs. No dependencies beyond
Lean core (no Mathlib).

## Contents

- `GraphPaths/Basic.lean`: `Digraph` (an adjacency relation), `Digraph.ofEdges`,
  the `Walk` type, and `length`, `append`, `support`, `snoc`, `single`, with
  lemmas: `append_assoc`, `nil_append`, `append_nil`, `length_append`,
  `support_append`, `length_support`.
- `GraphPaths/Reachable.lean`: `Digraph.Reachable` with `refl`, `trans`,
  `of_adj`, an induction principle, and `reachable_le` (reachability is the
  least reflexive, transitive relation containing `Adj`).
- `GraphPaths/Examples.lean`: compiling checks on a concrete 4-vertex graph.

## Usage

```toml
[[require]]
name = "graphpaths"
git = "https://github.com/yuvalmo-jfrog/graphpaths"
rev = "main"
```

```lean
import GraphPaths
open GraphPaths

example {V : Type} {G : Digraph V} {a b c : V}
    (p : Walk G a b) (q : Walk G b c) :
    (p.append q).length = p.length + q.length := Walk.length_append p q
```

## Build

```
lake build
```

The examples are checked as part of the normal build.

## License

MIT, see `LICENSE`.
