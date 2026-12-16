/-!
# Directed graphs and walks

A `Digraph V` is a binary adjacency relation on `V`. A `Walk G u v` is a finite
sequence of edges of `G` leading from `u` to `v`. Walks are data, so they can be
computed with, measured (`length`), and inspected (`support`).
-/

namespace GraphPaths

universe u

/-- A directed graph on vertex type `V`, given by its adjacency relation. -/
structure Digraph (V : Type u) where
  /-- `Adj a b` means there is an edge from `a` to `b`. -/
  Adj : V → V → Prop

variable {V : Type u}

/-- A graph from an explicit list of edges. -/
def Digraph.ofEdges [DecidableEq V] (es : List (V × V)) : Digraph V where
  Adj a b := (a, b) ∈ es

instance [DecidableEq V] (es : List (V × V)) (a b : V) :
    Decidable ((Digraph.ofEdges es).Adj a b) :=
  inferInstanceAs (Decidable ((a, b) ∈ es))

/-- A walk from `u` to `v` in `G`: a chain of edges. -/
inductive Walk (G : Digraph V) : V → V → Type u where
  /-- The empty walk at a vertex. -/
  | nil (v : V) : Walk G v v
  /-- Prepend an edge `u → v` to a walk starting at `v`. -/
  | cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) : Walk G u w

namespace Walk

variable {G : Digraph V}

/-- Number of edges in the walk. -/
def length {u v : V} : Walk G u v → Nat
  | nil _ => 0
  | cons _ p => p.length + 1

/-- Concatenate two walks. -/
def append {u v w : V} : Walk G u v → Walk G v w → Walk G u w
  | nil _, q => q
  | cons h p, q => cons h (p.append q)

/-- The vertices visited, in order, including both endpoints. -/
def support {u v : V} : Walk G u v → List V
  | nil v => [v]
  | cons _ p => u :: p.support

section
variable {u v w x : V}

/-- Add a single edge at the end of a walk. -/
def snoc (p : Walk G u v) (h : G.Adj v w) : Walk G u w :=
  p.append (cons h (nil w))

/-- A single-edge walk. -/
def single (h : G.Adj u v) : Walk G u v := cons h (nil v)

@[simp] theorem length_nil : (nil v : Walk G v v).length = 0 := rfl
@[simp] theorem length_cons (h : G.Adj u v) (p : Walk G v w) :
    (cons h p).length = p.length + 1 := rfl

@[simp] theorem nil_append (p : Walk G u v) : (nil u).append p = p := rfl

@[simp] theorem append_nil (p : Walk G u v) : p.append (nil v) = p := by
  induction p with
  | nil _ => rfl
  | cons h p ih => simp only [append, ih]

theorem append_assoc (p : Walk G u v) (q : Walk G v w) (r : Walk G w x) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | cons h p ih => simp only [append, ih]

@[simp] theorem length_append (p : Walk G u v) (q : Walk G v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [append]
  | cons h p ih => simp only [append, length_cons, ih]; omega

@[simp] theorem length_snoc (p : Walk G u v) (h : G.Adj v w) :
    (p.snoc h).length = p.length + 1 := by
  simp [snoc]

theorem support_ne_nil (p : Walk G u v) : p.support ≠ [] := by
  cases p <;> simp [support]

theorem support_eq_cons (p : Walk G u v) : ∃ l, p.support = u :: l := by
  cases p with
  | nil _ => exact ⟨[], rfl⟩
  | cons _ p => exact ⟨p.support, rfl⟩

@[simp] theorem length_support (p : Walk G u v) : p.support.length = p.length + 1 := by
  induction p with
  | nil _ => rfl
  | cons h p ih => simp [support, ih]

/-- Support of a concatenation: the shared middle vertex is listed once. -/
theorem support_append (p : Walk G u v) (q : Walk G v w) :
    (p.append q).support = p.support ++ q.support.tail := by
  induction p with
  | nil _ =>
    obtain ⟨l, hl⟩ := support_eq_cons q
    simp [append, support, hl]
  | cons h p ih => simp [append, support, ih]

end

end Walk

end GraphPaths
