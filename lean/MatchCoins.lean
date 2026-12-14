import MatchSpace
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! Fair streams, a shift, and single-coordinate reflections. -/
abbrev Bits := ℕ → Bool

def fair : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

instance : IsProbabilityMeasure fair := by
  constructor
  rw [fair,Measure.smul_apply,smul_eq_mul,Measure.add_apply,measure_univ,measure_univ]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

def coins : Measure Bits := Measure.infinitePi (fun _ => fair)

instance : IsProbabilityMeasure coins := by unfold coins; infer_instance

theorem fair_flip (s : Set Bool) : fair (Bool.not ⁻¹' s) = fair s := by
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s <;>
    simp [fair,Measure.dirac_apply,hf,ht]

def shift (x : Bits) : Bits := fun i => x (i+1)

def toggle (k : ℕ) (x : Bits) : Bits := fun i => if i = k then !(x i) else x i

theorem shift_mp : MeasurePreserving shift coins coins := by
  have hm : Measurable shift := measurable_pi_lambda _ fun i => measurable_pi_apply (i+1)
  refine ⟨hm, Measure.eq_infinitePi (fun _ : ℕ => fair) ?_⟩
  intro s t ht
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  let v (i : ℕ) := t (i-1)
  have hv (i : ℕ) (hi : i ∈ s.map e) : MeasurableSet (v i) := MeasurableSet.of_discrete
  have he : shift ⁻¹' (↑s : Set ℕ).pi t = (↑(s.map e) : Set ℕ).pi v := by
    ext x
    simp [Set.mem_pi, shift,v,e]
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht),he,coins,
    Measure.infinitePi_pi _ hv, Finset.prod_map]
  simp [v,e]

theorem toggle_mp (k) : MeasurePreserving (toggle k) coins coins := by
  let p (i : ℕ) : Bool → Bool := if i = k then Bool.not else id
  have eq (x : Bits) (i : ℕ) : toggle k x i = p i (x i) := by simp [toggle,p,ite_apply]
  have hm : Measurable (toggle k) := by
    apply measurable_pi_lambda
    intro i
    simp_rw [eq]
    exact (Measurable.of_discrete (f := p i)).comp (measurable_pi_apply i)
  refine ⟨hm, Measure.eq_infinitePi (fun _ : ℕ => fair) ?_⟩
  intro s t ht
  let v (i : ℕ) := p i ⁻¹' t i
  have hv (i) (_ : i ∈ s) : MeasurableSet (v i) := MeasurableSet.of_discrete
  have he : toggle k ⁻¹' (↑s : Set ℕ).pi t = (↑s : Set ℕ).pi v := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi,eq,v]
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet ht),he,coins,
    Measure.infinitePi_pi _ hv]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = k
  · simp only [v,p, if_pos h, fair_flip]
  · simp [v,p,h]

theorem shift_toggle (n) (x : Bits) :
    shift (toggle (n+1) x) = toggle n (shift x) := by
  funext i
  simp [toggle,shift]

@[simp] theorem shift_toggle_zero (x : Bits) : shift (toggle 0 x) = shift x := by
  funext i
  simp [toggle,shift]

end Matching

#print axioms Matching.fair_flip
#print axioms Matching.shift_mp
#print axioms Matching.toggle_mp
#print axioms Matching.shift_toggle
#print axioms Matching.shift_toggle_zero
