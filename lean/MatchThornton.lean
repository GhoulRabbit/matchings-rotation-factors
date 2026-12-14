import MatchGroup
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-!
Thornton's Question 5.1 in Kun and Tóth, Graphings with few circulations.

No graphing interface is assumed. The group action is a homomorphism
to permutations of the explicit standard atomless probability space.
A candidate matching may be completion-measurable, an involution only
almost everywhere and adjacent only almost everywhere. The prohibition
below holds even without separately requiring it to preserve measure.
-/

theorem standard_space : StandardBorelSpace Space := inferInstance

theorem atomless : NoAtoms law := inferInstance

theorem probability : IsProbabilityMeasure law := inferInstance

theorem thornton (I : Type*) [Countable I] :
    ∃ ρ : FreeGroup I →* Equiv.Perm Space,
      (∀ g, MeasurePreserving (ρ g) law law) ∧
      (∀ᵐ x ∂law, ∀ g, ρ g x = x → g = 1) ∧
      (∀ i (D : Set Space), MeasurableSet D →
        (∀ᵐ x ∂law, (ρ (FreeGroup.of i) x ∈ D ↔ x ∈ D)) →
        law D = 0 ∨ law Dᶜ = 0) ∧
      ¬ ∃ m : Space → Space, AEMeasurable m law ∧
        (∀ᵐ x ∂law, m (m x) = x) ∧
        (∀ᵐ x ∂law, ∃ i, m x = ρ (FreeGroup.of i) x ∨
                            m x = ρ (FreeGroup.of i)⁻¹ x) := by
  obtain ⟨c,hc⟩ := schedule (I := I)
  let f := generators c
  refine ⟨representation f, all_mp c, free_group (free hc), ?_, ?_⟩
  · intro i D hD h
    simp only [eval_letter] at h
    exact every_generator hc i D hD h
  · rintro ⟨m,hm,hi,he⟩
    apply no_matching hc m
    refine ⟨hm,hi,?_⟩
    filter_upwards [he] with x hx
    obtain ⟨i,he'⟩ := hx
    rw [map_inv, eval_letter] at he'
    rcases he' with e|e
    · exact ⟨(i,true),e⟩
    · exact ⟨(i,false),e⟩

end Matching

#print axioms Matching.standard_space
#print axioms Matching.atomless
#print axioms Matching.probability
#print axioms Matching.thornton
