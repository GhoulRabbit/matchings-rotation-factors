import MatchTail
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! A single prefix test can pick out any specified vertex on a finite
walk. The cell carrying its negative part is chosen off the entire walk. -/

theorem null_point (x : Space) : law {x} = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top law _)).mp
  have h (i : ℕ) : law.real {x} ≤ 1 * (side i : ℝ)⁻¹ := by
    have hsub : ({x} : Set Space) ⊆ {y | y i = x i} := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      exact congrFun hy i
    refine (measureReal_mono hsub (measure_ne_top law _)).trans ?_
    rw [Measure.real_def,coord_mass,ENNReal.toReal_inv,ENNReal.toReal_natCast,one_mul]
  exact le_antisymm (ge_of_tendsto (rate_lim 1) (Eventually.of_forall h)) measureReal_nonneg

instance law_noAtoms : NoAtoms law := ⟨null_point⟩

theorem unused (w : List Space) : ∃ y : Space, y ∉ w := by
  have h (w : List Space) : ∀ᵐ y ∂law, y ∉ w := by
    induction w with
    | nil => simp
    | cons x w ih =>
      have h₁ : ∀ᵐ y ∂law, y ≠ x := by simp [ae_iff]
      filter_upwards [ih,h₁] with z hz hzx using by simp [hz,hzx]
  exact (h w).exists

theorem detects (x y : Space) :
    ∀ᶠ n in atTop, (front n y = front n x ↔ y = x) := by
  by_cases h : y = x
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  exact ⟨fun e => False.elim (hi (front_eq.mp e i hn)), fun e => congrArg _ e⟩

theorem eventually_list {p : ℕ → Space → Prop} {w : List Space}
    (hp : ∀ y ∈ w, ∀ᶠ n in atTop, p n y) :
    ∀ᶠ n in atTop, ∀ y ∈ w, p n y := by
  induction w with
  | nil => simp
  | cons x w ih =>
    filter_upwards [hp x (List.mem_cons_self ..),
      ih (fun y hy => hp y (List.mem_cons_of_mem _ hy))] with n ha hb
    simpa only [List.forall_mem_cons] using And.intro ha hb

theorem separate (x : Space) (w : List Space) :
    ∃ t : Probe, t.test x = 1 ∧ ∀ y ∈ w, y ≠ x → t.test y = 0 := by
  obtain ⟨z,hz⟩ := unused (x::w)
  have hxz : x ≠ z := fun e => hz (List.mem_cons.mpr (Or.inl e.symm))
  have h₁ := eventually_list (w := x::w)
    (p := fun n y => front n y = front n z ↔ y = z) (fun y _ => detects z y)
  have h₂ := eventually_list (w := w)
    (p := fun n y => front n y = front n x ↔ y = x) (fun y _ => detects x y)
  obtain ⟨n,h1,h2⟩ := (h₁.and h₂).exists
  have hne : front n x ≠ front n z :=
    mt (h1 x (List.mem_cons_self ..)).mp hxz
  refine ⟨⟨n,front n x,front n z,hne⟩, by simp [Probe.test,Probe.value], ?_⟩
  intro y hy hyx
  have hyz : y ≠ z := fun e => hz (e ▸ List.mem_cons_of_mem x hy)
  have hx := mt (h2 y hy).mp hyx
  have hz' := mt (h1 y (List.mem_cons_of_mem x hy)).mp hyz
  simp [Probe.test,Probe.value,hx,hz']

end Matching

#print axioms Matching.null_point
#print axioms Matching.unused
#print axioms Matching.detects
#print axioms Matching.eventually_list
#print axioms Matching.separate
