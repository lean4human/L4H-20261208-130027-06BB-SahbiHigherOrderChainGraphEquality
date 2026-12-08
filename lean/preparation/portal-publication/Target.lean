import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset

/-- The degree of v into the selected vertex set S. -/
def SahbiChainStars.selectedDegree {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

def SahbiChainStars.IsKIndependent {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : Prop :=
  ∀ v ∈ S, SahbiChainStars.selectedDegree G S v < k

/-- For v outside S, the two alternatives in Lemma 2.2 put v at the
center or at a leaf of a star with k leaves in the graph on S ∪ {v}. -/
def SahbiChainStars.Covered {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (S : Finset V) (v : V) : Prop :=
  k ≤ SahbiChainStars.selectedDegree G S v ∨
    ∃ u ∈ S, G.Adj v u ∧ k ≤ SahbiChainStars.selectedDegree G S u + 1

def SahbiChainStars.IsStarForming {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : Prop :=
  ∀ v, v ∉ S → SahbiChainStars.Covered G k S v

def SahbiChainStars.IsMinimalStarForming {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) : Prop :=
  SahbiChainStars.IsStarForming G k S ∧
    ∀ T : Finset V, T ⊂ S → ¬ SahbiChainStars.IsStarForming G k T

noncomputable def SahbiChainStars.beta {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (SahbiChainStars.IsKIndependent G k)).sup Finset.card

noncomputable def SahbiChainStars.SF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ := by
  classical
  exact
    (Finset.univ.powerset.filter (SahbiChainStars.IsMinimalStarForming G k)).sup Finset.card

/-- A bipartition with neighborhoods linearly ordered by inclusion on one side. -/
def SahbiChainStars.IsChain {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ side : V → Bool,
    (∀ ⦃a b⦄, G.Adj a b → side a ≠ side b) ∧
    (∀ a b, side a = false → side b = false →
      G.neighborSet a ⊆ G.neighborSet b ∨ G.neighborSet b ⊆ G.neighborSet a)

/-- Every finite chain graph, represented on Fin n, and every k ≥ 3. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ),
    3 ≤ k → SahbiChainStars.IsChain G → SahbiChainStars.beta G k = SahbiChainStars.SF G k
