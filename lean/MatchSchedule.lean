import MatchSteps
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! One schedule for the two incidence operators. Each test aimed at
one generator is repeated arbitrarily far out, with all other costs zero. -/
variable {I : Type*}

def Runs (c : I → Plan) (i : I) (s : Bool) (t : Probe) (n : ℕ) : Prop :=
  (∀ j, (c j n).1 = s) ∧ Task.cost (c i n).2 = t.test ∧
    ∀ j, j ≠ i → Task.cost (c j n).2 = 0

def Universal (c : I → Plan) : Prop :=
  ∀ i s t (N : ℕ), ∃ n ≥ N, Runs c i s t n

theorem schedule [Countable I] : ∃ c : I → Plan, Universal c := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat (Option (I × Bool × Probe))
  let c : I → Plan := fun j n =>
    match f (Nat.unpair n).1 with
    | none => (false, none)
    | some (i,s,t) =>
      (s, if h : t.k ≤ n then if j = i then some ⟨t,h⟩ else none else none)
  refine ⟨c, ?_⟩
  intro i s t N
  obtain ⟨m,hm⟩ := hf (some (i,s,t))
  have hn : max N t.k ≤ Nat.pair m (max N t.k) := Nat.right_le_pair _ _
  have hk := (le_max_right N t.k).trans hn
  refine ⟨Nat.pair m (max N t.k),(le_max_left N t.k).trans hn,?_⟩
  refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
  · simp [c, Nat.unpair_pair, hm]
  · simp [c, Nat.unpair_pair, hm, hk, Task.cost]
  · simp [c, Nat.unpair_pair, hm, hk, hj, Task.cost]
    rfl

end Matching

#print axioms Matching.schedule
