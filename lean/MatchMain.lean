import MatchThornton
import MatchSlots
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-! The action theorem is independent of the four-label coding
theorem. The latter formalizes the solution space used in the
reduction, up to the realization by measure-preserving maps. -/

theorem rigid_action (I : Type*) [Countable I] :
    ∃ ρ : FreeGroup I →* Equiv.Perm Space,
      (∀ g, MeasurePreserving (ρ g) law law) ∧
      (∀ᵐ x ∂law, ∀ g, ρ g x = x → g = 1) ∧
      (∀ i (D : Set Space), MeasurableSet D →
        (∀ᵐ x ∂law, (ρ (FreeGroup.of i) x ∈ D ↔ x ∈ D)) →
        law D = 0 ∨ law Dᶜ = 0) ∧
      (∀ (E : I → Set Space) (b : ℝ), (∀ i, MeasurableSet (E i)) →
        (∀ᵐ x ∂law, HasSum
          (fun i => bit (E i) (ρ (FreeGroup.of i)⁻¹ x) + bit (E i) x) b) →
        ∃ A : Finset I, b = 2 * A.card ∧ ∀ᵐ x ∂law, ∀ i, (x ∈ E i ↔ i ∈ A)) ∧
      ¬ ∃ m : Space → Space, AEMeasurable m law ∧
        (∀ᵐ x ∂law, m (m x) = x) ∧
        (∀ᵐ x ∂law, ∃ i, m x = ρ (FreeGroup.of i) x ∨
                            m x = ρ (FreeGroup.of i)⁻¹ x) := by
  obtain ⟨c,hc⟩ := schedule (I := I)
  let f := generators c
  refine ⟨representation f, all_mp c, free_group (free hc), ?_, ?_, ?_⟩
  · intro i D hD h
    simp only [eval_letter] at h
    exact every_generator hc i D hD h
  · intro E b hm hb
    apply only_classes hc E b hm
    simp only [map_inv,eval_letter] at hb
    exact hb
  · rintro ⟨m,hm,hi,he⟩
    apply no_matching hc m
    refine ⟨hm,hi,?_⟩
    filter_upwards [he] with x hx
    obtain ⟨i,he'⟩ := hx
    rw [map_inv, eval_letter] at he'
    rcases he' with e|e
    · exact ⟨(i,true),e⟩
    · exact ⟨(i,false),e⟩

theorem solution_space (T : Tree) :
    (∀ a, BranchOf T a → Covered T (code a)) ∧
    (∀ m, Covered T m → ∃! a : Branch, BranchOf T a ∧ ∀ w j, m w j =ᵐ[coins] code a w j) ∧
    (∀ (m : Rows) (r : ℕ → Rows) (S : ℕ → Tree), Covered T m → (∀ n, Covered (S n) (r n)) →
      (RowLimit atTop r m ↔ Tendsto (read ∘ r) atTop (𝓝 (read m)))) := by
  simp only [covered_iff]
  exact ⟨fun _ ha => rules_code ha, fun _ hm => unique_branch hm,
    fun _ _ _ hm hr => convergence_iff hr hm⟩

end Matching

#print axioms Matching.rigid_action
#print axioms Matching.solution_space
