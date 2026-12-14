import MatchSpace
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

def Respects (n : ℕ) (f : Space → Space) :=
  ∀ ⦃x y : Space⦄, front n x = front n y → front n (f x) = front n (f y)

theorem res_comp {n : ℕ} {f g : Space → Space} (h : Respects n f)
    (k : Respects n g) : Respects n (f ∘ g) := fun _ _ e => h (k e)

theorem meas_of_res {f : Space → Space} (m : ℕ) (h : ∀ n ≥ m, Respects n f) :
    Measurable f := by
  apply measurable_pi_lambda
  intro i
  let n := max m (i+1)
  let a := fun p : Front n => f (pad p) i
  have eq : (fun x => f x i) = a ∘ front n := by
    funext x
    exact front_eq.mp (h n (le_max_left _ _) (front_pad (front n x)).symm)
      i (Nat.lt_of_succ_le (le_max_right _ _))
  rw [eq]
  exact (Measurable.of_discrete (f := a)).comp (front_meas n)

theorem mp_of_res (p : Equiv.Perm Space) (m : ℕ)
    (h : ∀ n ≥ m, Respects n p) (k : ∀ n ≥ m, Respects n p.symm) :
    MeasurePreserving p law law := by
  have hm := meas_of_res m h
  refine ⟨hm, law_unique m ?_⟩
  intro n hn a
  rw [Measure.map_apply hm (cell_meas a)]
  have e : p ⁻¹' cell a = cell (front n (p.symm (pad a))) := by
    ext x
    change front n (p x) = a ↔ front n x = front n (p.symm (pad a))
    constructor
    · intro hx
      have h0 := k n hn (hx.trans (front_pad a).symm)
      simpa using h0
    · intro hx
      simpa using h n hn hx
  rw [e,mass,mass]

def replaceBlock {k : ℕ} (a : Front k) (x : Space) : Space :=
  fun i => if h : i < k then a ⟨i,h⟩ else x i

@[simp] theorem front_replace {k : ℕ} (a : Front k) (x : Space) :
    front k (replaceBlock a x) = a := by
  funext i
  simp [front,replaceBlock,i.isLt]

@[simp] theorem restore {k : ℕ} (a : Front k) (x : Space) :
    replaceBlock (front k x) (replaceBlock a x) = x := by
  funext i
  by_cases h : i < k <;> simp [replaceBlock,h,front]

@[simp] theorem replace_self {k : ℕ} (x : Space) :
    replaceBlock (front k x) x = x := by
  funext i
  by_cases h : i < k <;> simp [replaceBlock,h,front]

theorem replace_far {k : ℕ} {i : ℕ} (a : Front k) (x : Space) (h : k ≤ i) :
    replaceBlock a x i = x i := dif_neg (not_lt.mpr h)

theorem replace_res {n k : ℕ} {x y : Space} (a : Front k) (he : front n x = front n y) :
    front n (replaceBlock a x) = front n (replaceBlock a y) := by
  apply front_eq.mpr
  intro i hi
  by_cases h : i < k <;> simp [replaceBlock,h,front_eq.mp he i hi]

theorem update_res {n k : ℕ} {x y : Space} (a : Digit k) (he : front n x = front n y) :
    front n (Function.update x k a) = front n (Function.update y k a) := by
  apply front_eq.mpr
  intro i hi
  by_cases h : i = k
  · subst i; simp
  · simpa [Function.update_of_ne h] using front_eq.mp he i hi

theorem update_early {n k : ℕ} (x : Space) (a : Digit k) (h : n ≤ k) :
    front n (Function.update x k a) = front n x :=
  front_eq.mpr fun _ hi => Function.update_of_ne (lt_of_lt_of_le hi h).ne _ _

theorem replace_update {n k : ℕ} (x : Space) (a : Front k) (b : Digit n) (h : k ≤ n) :
    replaceBlock a (Function.update x n b) = Function.update (replaceBlock a x) n b := by
  funext i
  by_cases hi : i = n
  · subst i; simp [replace_far a _ h]
  · simp [Function.update_of_ne hi,replaceBlock]

end Matching

#print axioms Matching.res_comp
#print axioms Matching.meas_of_res
#print axioms Matching.mp_of_res
#print axioms Matching.front_replace
#print axioms Matching.restore
#print axioms Matching.replace_self
#print axioms Matching.replace_far
#print axioms Matching.replace_res
#print axioms Matching.update_res
#print axioms Matching.update_early
#print axioms Matching.replace_update
