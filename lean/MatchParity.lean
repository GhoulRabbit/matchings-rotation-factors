import MatchCoins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! Flipping any one coordinate reverses a hypothetical infinite
parity. In particular a far-away flip halves every fixed cylinder.
This also halves the parity event itself, a contradiction. -/

theorem distant_flip {D : Set Bits} (hm : MeasurableSet D)
    (h : ∀ n, ∀ᵐ x ∂coins, toggle n x ∈ D ↔ x ∉ D) :
    coins.restrict D + coins.restrict D = coins := by
  apply Measure.eq_infinitePi (fun _ : ℕ => fair)
  intro s t ht
  let n := s.sup id + 1
  let R := (↑s : Set ℕ).pi t
  have hR : MeasurableSet R := MeasurableSet.pi s.countable_toSet ht
  have he (x : Bits) : toggle n x ∈ R ↔ x ∈ R := by
    unfold R
    simp only [Set.mem_pi, Finset.mem_coe]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    have hi' : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    rw [toggle, if_neg hi'.ne]
  have heq : toggle n ⁻¹' (R ∩ D) =ᵐ[coins] R \ D := by
    filter_upwards [h n] with x hx
    exact propext (and_congr (he x) hx)
  have hl : coins (R ∩ D) = coins (R \ D) :=
    ((toggle_mp n).measure_preimage (hR.inter hm).nullMeasurableSet).symm.trans
      (measure_congr heq)
  rw [Measure.add_apply,Measure.restrict_apply hR]
  change coins (R ∩ D) + coins (R ∩ D) = _
  exact (congrArg (fun y => coins (R ∩ D) + y) hl).trans
    ((measure_inter_add_diff R hm).trans (Measure.infinitePi_pi _ ht))

theorem no_flips {g : Bits → Bool} (hm : Measurable g)
    (h : ∀ n, ∀ᵐ x ∂coins, g (toggle n x) = !(g x)) : False := by
  let D := {x | g x = true}
  have hD : MeasurableSet D := hm (measurableSet_singleton true)
  have ht (n) : ∀ᵐ x ∂coins, toggle n x ∈ D ↔ x ∉ D := by
    filter_upwards [h n] with x hx
    simp [D,hx]
  have hf (n) : ∀ᵐ x ∂coins, toggle n x ∈ Dᶜ ↔ x ∉ Dᶜ := by
    filter_upwards [ht n] with x hx using not_congr hx
  have h₁ := distant_flip hD ht
  have h₂ := distant_flip hD.compl hf
  have hc : coins Dᶜ = 0 := by
    calc
      _ = (coins.restrict D + coins.restrict D) Dᶜ := by rw [h₁]
      _ = 0 := by simp [Measure.add_apply,Measure.restrict_apply hD.compl]
  have hd : coins D = 0 := by
    calc
      _ = (coins.restrict Dᶜ + coins.restrict Dᶜ) D := by rw [h₂]
      _ = 0 := by simp [Measure.add_apply,Measure.restrict_apply hD]
  have he := measure_add_measure_compl (μ := coins) hD
  simp [hc,hd] at he

def xorStep (u v : Bits → Bool) : Prop :=
  ∀ᵐ x ∂coins, u x = (x 0 ^^ v (shift x))

theorem xor_flip {g : ℕ → Bits → Bool} (he : ∀ k, xorStep (g k) (g (k+1)))
    (n k : ℕ) : ∀ᵐ x ∂coins, g k (toggle n x) = !(g k x) := by
  have ha (i j : ℕ) := (toggle_mp i).quasiMeasurePreserving.ae
    (p := fun x => g j x = (x 0 ^^ g (j+1) (shift x))) (he j)
  induction n generalizing k with
  | zero =>
    filter_upwards [he k, ha 0 k] with x hx hh
    rw [hh,hx,shift_toggle_zero]
    have h0 : toggle 0 x 0 = !(x 0) := by simp [toggle]
    rw [h0]
    cases x 0 <;> cases g (k+1) (shift x) <;> rfl
  | succ n ih =>
    have h' := shift_mp.quasiMeasurePreserving.ae
      (p := fun x => g (k+1) (toggle n x) = !(g (k+1) x)) (ih (k+1))
    filter_upwards [he k,ha (n+1) k,h'] with x hx hh hs
    rw [hh,hx,shift_toggle,hs]
    have h0 : toggle (n+1) x 0 = x 0 := by simp [toggle]
    rw [h0]
    cases x 0 <;> cases g (k+1) (shift x) <;> rfl

theorem no_infinite_wait {g : ℕ → Bits → Bool} (hm : Measurable (g 0))
    (he : ∀ k, xorStep (g k) (g (k+1))) : False :=
  no_flips hm (fun n => xor_flip he n 0)

end Matching

#print axioms Matching.distant_flip
#print axioms Matching.no_flips
#print axioms Matching.xor_flip
#print axioms Matching.no_infinite_wait
