import MatchTurn
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

def face (n : ℕ) : Set Space := {x | wall (x n)}
def danger (n : ℕ) : Set Space := ⋃ j : ℕ, face (n+j)
def safe : Set Space := ⋃ n : ℕ, (danger n)ᶜ

theorem face_meas (n : ℕ) : MeasurableSet (face n) := by
  have h (a : Digit n) : MeasurableSet {x : Space | x n = a} :=
    (measurable_pi_apply n) (measurableSet_singleton a)
  exact (h 0).union (h (last n))

theorem danger_meas (n : ℕ) : MeasurableSet (danger n) :=
  MeasurableSet.iUnion fun i => face_meas (n+i)

theorem safe_meas : MeasurableSet safe :=
  MeasurableSet.iUnion fun i => (danger_meas i).compl

theorem no_wall {n m : ℕ} {x : Space} (h : x ∉ danger n) (hm : n ≤ m) : ¬ wall (x m) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact fun he => h (Set.mem_iUnion.mpr ⟨i,he⟩)

theorem danger_mono {n m : ℕ} (hm : n ≤ m) : danger m ⊆ danger n := by
  intro x hx
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
  by_contra hn
  exact no_wall hn (le_trans hm (Nat.le_add_right _ k)) hk

theorem safe_iff {x : Space} : x ∈ safe ↔ ∃ n : ℕ, x ∉ danger n := by
  simp [safe]

theorem face_size (n : ℕ) : law.real (face n) ≤ 2 * (side n : ℝ)⁻¹ := by
  have h (a : Digit n) : law.real {x | x n = a} = (side n : ℝ)⁻¹ := by
    rw [Measure.real_def,coord_mass,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  exact (measureReal_union_le (μ := law) {x | x n = 0} {x | x n = last n}).trans
    (by rw [h,h,two_mul])

theorem side_bound (n : ℕ) : (4 : ℝ) ≤ (side n : ℝ) := by exact_mod_cast side_big n

theorem side_growth (n j : ℕ) :
    (side (n+j) : ℝ)⁻¹ ≤ (side n : ℝ)⁻¹ * (1 / 2 : ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := side_bound (n+j)
    have h0 : (0 : ℝ) < side (n+j) := by linarith
    rw [← Nat.add_assoc,side_succ,Nat.cast_pow,pow_succ (1 / 2 : ℝ) j,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/2))
    have hg : (2 : ℝ) * side (n+j) ≤ (side (n+j) : ℝ)^3 := by
      nlinarith [mul_nonneg h0.le (show (0 : ℝ) ≤ (side (n+j) : ℝ)^2 - 2 by nlinarith)]
    rw [show (side (n+j) : ℝ)⁻¹ * (1 / 2 : ℝ) = (2 * side (n+j) : ℝ)⁻¹ by
      rw [mul_inv]; ring]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hg

theorem danger_size (n : ℕ) : law.real (danger n) ≤ 4 * (side n : ℝ)⁻¹ := by
  let b : ℕ → ℝ := fun j => (2 * (side n : ℝ)⁻¹) * (1 / 2 : ℝ)^j
  have hb (j : ℕ) : 0 ≤ b j := by unfold b; positivity
  have hs : Summable b := (summable_geometric_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have ht : (∑' j, b j) = 4 * (side n : ℝ)⁻¹ := by
    unfold b
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hf (j : ℕ) : law (face (n+j)) ≤ ENNReal.ofReal (b j) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top law _)]
    apply ENNReal.ofReal_le_ofReal
    refine (face_size (n+j)).trans ?_
    rw [show b j = 2 * ((side n : ℝ)⁻¹ * (1 / 2 : ℝ)^j) from mul_assoc _ _ _]
    exact mul_le_mul_of_nonneg_left (side_growth n j) (by norm_num)
  apply ENNReal.toReal_le_of_le_ofReal (by have := side_bound n; positivity)
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hf).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg hb hs,ht]

theorem side_lim : Tendsto (fun n => (side n : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  exact (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 4)).comp
    (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3))

theorem rate_lim (c : ℝ) :
    Tendsto (fun n => c * (side n : ℝ)⁻¹) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero.comp side_lim).const_mul c

theorem safe_ae : ∀ᵐ x ∂law, x ∈ safe := by
  have h (n : ℕ) : law.real safeᶜ ≤ 4 * (side n : ℝ)⁻¹ := by
    apply le_trans _ (danger_size n)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    by_contra hf
    exact hx (safe_iff.mpr ⟨n,hf⟩)
  rw [ae_iff]
  change law safeᶜ = 0
  apply (measureReal_eq_zero_iff (measure_ne_top law _)).mp
  exact le_antisymm (ge_of_tendsto (rate_lim 4) (Eventually.of_forall h)) measureReal_nonneg

end Matching

#print axioms Matching.face_meas
#print axioms Matching.danger_meas
#print axioms Matching.safe_meas
#print axioms Matching.no_wall
#print axioms Matching.danger_mono
#print axioms Matching.safe_iff
#print axioms Matching.face_size
#print axioms Matching.side_bound
#print axioms Matching.side_growth
#print axioms Matching.danger_size
#print axioms Matching.side_lim
#print axioms Matching.rate_lim
#print axioms Matching.safe_ae
