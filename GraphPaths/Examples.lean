import GraphPaths.Reachable

/-!
# Examples

Compiling checks on a concrete four-vertex graph: `0 → 1 → 2 → 3`, plus `2 → 0`.
Vertex `3` is a sink.
-/

namespace GraphPaths.Examples

open GraphPaths

/-- The example graph. -/
abbrev g : Digraph (Fin 4) := Digraph.ofEdges [(0, 1), (1, 2), (2, 3), (2, 0)]

theorem e01 : g.Adj 0 1 := by decide
theorem e12 : g.Adj 1 2 := by decide
theorem e23 : g.Adj 2 3 := by decide
theorem e20 : g.Adj 2 0 := by decide

/-- Walk `0 → 1 → 2 → 3`. -/
def w03 : Walk g 0 3 := .cons e01 (.cons e12 (.cons e23 (.nil 3)))

/-- Walk `0 → 1 → 2 → 0` (a cycle). -/
def cyc : Walk g 0 0 := .cons e01 (.cons e12 (.cons e20 (.nil 0)))

example : w03.length = 3 := rfl
example : w03.support = [0, 1, 2, 3] := rfl
example : (cyc.append w03).length = 6 := by simp [cyc, w03]
example : (cyc.append w03).support = [0, 1, 2, 0, 1, 2, 3] := rfl

/-- Reachability by transitivity: `0 ⇝ 3`, from two pieces. -/
example : g.Reachable 0 3 :=
  (Digraph.Reachable.of_adj e01).trans
    (Digraph.Reachable.of_walk (.cons e12 (.cons e23 (.nil 3))))

/-- Every vertex reaches itself. -/
example (v : Fin 4) : g.Reachable v v := Digraph.Reachable.refl v

/-- Appending is associative. -/
example : (cyc.append cyc).append w03 = cyc.append (cyc.append w03) :=
  Walk.append_assoc _ _ _

/-- The edge relation is decidable, so edge facts are checked by `decide`. -/
example : ¬ g.Adj 3 0 := by decide

end GraphPaths.Examples
