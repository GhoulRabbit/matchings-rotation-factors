import MatchInvolution
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

variable {I : Type*} {c : I → Plan}

theorem one_label (hc : Universal c) (i : I) :
    Universal (fun _ : Unit => c i) := by
  intro u s t N
  obtain ⟨n,hn,hs,ht,_⟩ := hc i s t N
  exact ⟨n,hn,fun _ => hs i,ht,fun v hv => (hv (Subsingleton.elim v u)).elim⟩

theorem every_generator [Countable I] (hc : Universal c) (i : I) :
    ErgodicGenerator (generators c i) := by
  intro D hm he
  have eq : ∀ᵐ x ∂law, (back (c i)).limit x ∈ D ↔ x ∈ D := by
    have h := (back (c i)).limit_mp.quasiMeasurePreserving.ae
      (p := fun x => Regular c x ∧ (generators c i x ∈ D ↔ x ∈ D))
      ((regular_ae c).and he)
    filter_upwards [h, forth_inv (c i)] with x hx hi
    have hg : generators c i ((back (c i)).limit x) = x :=
      (traversal hx.1 (i,true)).trans hi
    exact hx.2.symm.trans (by rw [hg])
  have hE : Equation false (fun _ : Unit => c i) (fun _ => D) 0 := by
    filter_upwards [eq] with x hx
    have ht : bit D ((back (c i)).limit x) = bit D x := by
      by_cases hy : x ∈ D
      · simp [bit,hy,hx.mpr hy]
      · simp [bit,hy,mt hx.mp hy]
    simp [inc,sgn,ht]
  obtain ⟨v,hv,hb⟩ := rigidity (one_label hc i) (fun _ => hm) hE ()
  rcases hv with rfl|rfl
  · left
    have hd : ∀ᵐ x ∂law, x ∉ D := by
      filter_upwards [hb] with x hx
      intro h
      simp [bit,h] at hx
    simpa only [ae_iff,not_not,Set.setOf_mem_eq] using hd
  · right
    have hd : ∀ᵐ x ∂law, x ∈ D := by
      filter_upwards [hb] with x hx
      exact (Set.indicator_eq_one_iff_mem ℝ).mp hx
    exact ae_iff.mp hd

/-- Exactly a finite union of whole generator classes. -/
def OnlyClasses (f : I → Aut) : Prop :=
  ∀ (E : I → Set Space) (b : ℝ), (∀ i, MeasurableSet (E i)) →
    SubgraphDegree f E b → ∃ A : Finset I, b = 2 * A.card ∧
      ∀ᵐ x ∂law, ∀ i, (x ∈ E i ↔ i ∈ A)

theorem finite_bits {a : I → ℝ} {b : ℝ} (ha : ∀ i, a i = 0 ∨ a i = 1)
    (hs : HasSum (fun i => a i + a i) b) :
    ∃ A : Finset I, b = 2 * A.card ∧ ∀ i, (a i = 1 ↔ i ∈ A) := by
  have he := hs.summable.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hfin : {i | a i = 1}.Finite := by
    refine (mem_cofinite.mp he).subset ?_
    intro i hi
    change ¬ a i + a i < 1
    change a i = 1 at hi
    norm_num [hi]
  let A := hfin.toFinset
  have hA (i : I) : a i = 1 ↔ i ∈ A := hfin.mem_toFinset.symm
  refine ⟨A,?_,hA⟩
  have ht : ∀ i ∉ A, a i + a i = 0 := by
    intro i hi
    rw [(ha i).resolve_right (mt (hA i).mp hi), add_zero]
  rw [hs.unique (hasSum_sum_of_ne_finset_zero ht)]
  calc
    _ = ∑ _i ∈ A, (2:ℝ) := Finset.sum_congr rfl fun i hi => by
      rw [(hA i).mpr hi]; norm_num
    _ = _ := by simp [mul_comm]

theorem only_classes [Countable I] (hc : Universal c) : OnlyClasses (generators c) := by
  intro E b hm he
  have hg := edge_degree he
  choose a ha hh using rigidity_all hc hm hg
  have ht := ae_all_iff.mpr fun i => translated_bit (c i) (hh i)
  obtain ⟨x,hx,h₁,h₂⟩ := (hg.and ((ae_all_iff.mpr hh).and ht)).exists
  have hs : HasSum (fun i => a i + a i) b := by
    simpa only [inc,sgn,if_true,one_mul,h₁,h₂] using hx
  obtain ⟨A,hb,hA⟩ := finite_bits ha hs
  refine ⟨A,hb,?_⟩
  filter_upwards [ae_all_iff.mpr hh] with y hy i
  rw [← hA i, ← hy i]
  exact (Set.indicator_eq_one_iff_mem ℝ).symm

/-- Point-base case of the incidence theorem, for every countable
index set of generators, including countably infinite rank. -/
theorem point_base (I : Type*) [Countable I] :
    ∃ f : I → Aut, Preserves f ∧ EssentiallyFree f ∧
      (∀ i, ErgodicGenerator (f i)) ∧ OnlyClasses f ∧
      ∀ m : Space → Space, ¬ IsMatching f m := by
  obtain ⟨p,hp⟩ := schedule (I := I)
  exact ⟨generators p, preserves p, free hp, every_generator hp,
    only_classes hp, no_matching hp⟩

end Matching

#print axioms Matching.one_label
#print axioms Matching.every_generator
#print axioms Matching.finite_bits
#print axioms Matching.only_classes
#print axioms Matching.point_base
