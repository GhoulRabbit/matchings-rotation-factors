import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Indicator
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

def side (n : ℕ) : ℕ := 4 ^ (3 ^ n)

theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

instance (n : ℕ) : NeZero (side n) := ⟨(side_pos n).ne'⟩

theorem side_big (n : ℕ) : 4 ≤ side n := by
  unfold side
  have h : 0 < 3 ^ n := by positivity
  simpa using Nat.pow_le_pow_right (show 0 < 4 by decide) h

theorem side_succ (n : ℕ) : side (n+1) = side n ^ 3 := by
  simp only [side,pow_succ 3 n,pow_mul]

abbrev Digit (n : ℕ) := Fin (side n)
abbrev Space := (i : ℕ) → Digit i
abbrev Front (n : ℕ) := (i : Fin n) → Digit i.val

def uniform (i : ℕ) : Measure (Digit i) :=
  (side i : ℝ≥0∞)⁻¹ • Measure.count

instance (i : ℕ) : IsProbabilityMeasure (uniform i) := by
  constructor
  have h : Measure.count (Set.univ : Set (Digit i)) = (side i : ℝ≥0∞) := by
    simp [Digit]
  rw [uniform,Measure.smul_apply,smul_eq_mul,h]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (side_pos i).ne') (by simp)

theorem single (i : ℕ) (a : Digit i) : uniform i {a} = (side i : ℝ≥0∞)⁻¹ := by
  simp [uniform,Measure.count_singleton]

def law : Measure Space := Measure.infinitePi uniform
instance : IsProbabilityMeasure law := by unfold law; infer_instance

def front (n : ℕ) (x : Space) : Front n := fun i => x i.val
def cell {n : ℕ} (a : Front n) : Set Space := front n ⁻¹' {a}

theorem front_meas (n : ℕ) : Measurable (front n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)

theorem cell_meas {n : ℕ} (a : Front n) : MeasurableSet (cell a) :=
  (front_meas n) (measurableSet_singleton a)

theorem front_eq {x y : Space} {n : ℕ} :
    front n x = front n y ↔ ∀ i < n, x i = y i := by
  constructor
  · exact fun h i hi => congrFun h ⟨i,hi⟩
  · exact fun h => funext fun i => h i.val i.isLt

theorem shorter {x y : Space} {n k : ℕ} (h : front n x = front n y) (hk : k ≤ n) :
    front k x = front k y :=
  front_eq.mpr fun i hi => front_eq.mp h i (lt_of_lt_of_le hi hk)

def pad {n : ℕ} (a : Front n) : Space :=
  fun i => if h : i < n then a ⟨i,h⟩ else 0

@[simp] theorem front_pad {n : ℕ} (a : Front n) : front n (pad a) = a := by
  funext i
  simp [front,pad,i.isLt]

theorem cell_set {n : ℕ} (a : Front n) :
    cell a = (↑(Finset.range n) : Set ℕ).pi (fun i => {pad a i}) := by
  ext x
  change front n x = a ↔ ∀ i ∈ (↑(Finset.range n) : Set ℕ), x i = pad a i
  have h := front_eq (x := x) (y := pad a) (n := n)
  simpa using h

theorem mass {n : ℕ} (a : Front n) :
    law (cell a) = ∏ i ∈ Finset.range n, (side i : ℝ≥0∞)⁻¹ := by
  rw [cell_set, law, Measure.infinitePi_pi uniform (fun i _ => measurableSet_singleton _)]
  simp only [single]

theorem coord_mass (i : ℕ) (a : Digit i) :
    law {x | x i = a} = (side i : ℝ≥0∞)⁻¹ := by
  let z : Space := Function.update 0 i a
  have h : {x : Space | x i = a} = (↑({i} : Finset ℕ) : Set ℕ).pi (fun j => {z j}) := by
    ext x
    simp [Set.mem_pi,z]
  rw [h,law,Measure.infinitePi_pi uniform (fun i _ => measurableSet_singleton _)]
  simp [single]

theorem law_unique {μ : Measure Space} (m : ℕ)
    (h : ∀ n ≥ m, ∀ a : Front n, μ (cell a) = law (cell a)) : μ = law := by
  classical
  apply Measure.eq_infinitePi uniform
  intro s t ht
  let n := max m (s.sup id + 1)
  have hn (i : ℕ) (hi : i ∈ s) : i < n :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_right _ _)
  let R := (↑s : Set ℕ).pi t
  let F := Finset.univ.filter (fun a : Front n => pad a ∈ R)
  have hf : R = front n ⁻¹' (↑F : Set (Front n)) := by
    ext x
    change x ∈ R ↔ front n x ∈ F
    simp only [F,Finset.mem_filter,Finset.mem_univ,true_and]
    unfold R
    simp only [Set.mem_pi,Finset.mem_coe]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp [pad,hn i hi,front]
  have mm (ν : Measure Space) : ν R = ∑ b ∈ F, ν (cell b) := by
    rw [hf]
    exact (sum_measure_preimage_singleton F (f := front n) (fun a _ => cell_meas a)).symm
  change μ R = _
  rw [mm, Finset.sum_congr rfl (fun b _ => h n (le_max_left _ _) b),← mm]
  exact Measure.infinitePi_pi uniform ht

end Matching

#print axioms Matching.side_pos
#print axioms Matching.side_big
#print axioms Matching.side_succ
#print axioms Matching.single
#print axioms Matching.front_meas
#print axioms Matching.cell_meas
#print axioms Matching.front_eq
#print axioms Matching.shorter
#print axioms Matching.front_pad
#print axioms Matching.cell_set
#print axioms Matching.mass
#print axioms Matching.coord_mass
#print axioms Matching.law_unique
