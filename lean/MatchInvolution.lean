import MatchAction
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! The matching may be merely measurable for the completion of the
measure. Use a Borel version to define edge sets. Endpoint tests require
comparing the version at the vertex and at all incoming neighbors. -/

variable {I : Type*}

def selected (f : I → Aut) (m : Space → Space) (i : I) := {x | m x = f i x}

theorem selected_meas (f : I → Aut) {m : Space → Space} (hm : Measurable m) (i : I) :
    MeasurableSet (selected f m i) := measurableSet_eq_fun hm (f i).measurable

theorem plus_single {f : I → Aut} {x : Space} {m g : Space → Space}
    (hi : Function.Injective (fun a : Letter I => traverse f a x))
    (hx : m x = g x) (hm : m (m x) = x)
    (hb : ∀ i, m ((f i).symm x) = g ((f i).symm x) ∧
      m (m ((f i).symm x)) = (f i).symm x)
    {a : Letter I} (ha : m x = traverse f a x) :
    HasSum (fun i => bit (selected f g i) ((f i).symm x) + bit (selected f g i) x) 1 := by
  classical
  have hout (i : I) : x ∈ selected f g i ↔ a = (i,true) := by
    change g x = f i x ↔ _
    rw [← hx, ha]
    exact show traverse f a x = traverse f (i,true) x ↔ a = (i,true) from hi.eq_iff
  have hin (i : I) : (f i).symm x ∈ selected f g i ↔ a = (i,false) := by
    change g ((f i).symm x) = f i ((f i).symm x) ↔ _
    rw [← (hb i).1, MeasurableEquiv.apply_symm_apply]
    have h : m ((f i).symm x) = x ↔ m x = (f i).symm x := by
      constructor
      · intro e
        have h' := (hb i).2
        rwa [e] at h'
      · intro e
        rwa [e] at hm
    rw [h,ha]
    exact show traverse f a x = traverse f (i,false) x ↔ a = (i,false) from hi.eq_iff
  have he (i : I) :
      bit (selected f g i) ((f i).symm x) + bit (selected f g i) x =
        if i = a.1 then (1:ℝ) else 0 := by
    simp only [bit, Set.indicator, hin, hout, Pi.one_apply]
    rcases a with ⟨j, _|_⟩ <;> by_cases h : i = j <;> simp [h,Ne.symm]
  simp_rw [he]
  exact hasSum_ite_eq _ _

variable [Countable I] {c : I → Plan}

theorem no_matching (hc : Universal c) (m : Space → Space) :
    ¬ IsMatching (generators c) m := by
  rintro ⟨hmeas,hinv,hmove⟩
  let g := hmeas.mk m
  have heq : ∀ᵐ x ∂law, m x = g x := hmeas.ae_eq_mk
  have hback : ∀ᵐ x ∂law, ∀ i, m ((generators c i).symm x) = g ((generators c i).symm x)
      ∧ m (m ((generators c i).symm x)) = (generators c i).symm x := by
    refine ae_all_iff.mpr fun i => ?_
    exact (complete_mp c (i,false)).quasiMeasurePreserving.ae
      (p := fun x => m x = g x ∧ m (m x) = x) (heq.and hinv)
  apply no_unit_all hc (selected_meas (generators c) hmeas.measurable_mk)
  apply edge_degree
  filter_upwards [regular_ae c,heq,hinv,hmove,hback] with x hx hl hi hv hb
  obtain ⟨a,ha⟩ := hv
  have hinj : Function.Injective (fun a => traverse (generators c) a x) := by
    intro a b e
    change traverse (generators c) a x = traverse (generators c) b x at e
    rw [traversal hx, traversal hx] at e
    exact separate_moves hc hx e
  exact plus_single hinj hl hi hb ha

end Matching

#print axioms Matching.selected_meas
#print axioms Matching.plus_single
#print axioms Matching.no_matching
