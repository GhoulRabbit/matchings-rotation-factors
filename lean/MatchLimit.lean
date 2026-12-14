import MatchSteps
import MatchTail
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace Matching

/-!
In each direction a digit stabilizes as soon as every later input digit
is off both faces.  We use this simultaneous prefix estimate to recover
the inverse, without assuming that pointwise limits commute with composition.
-/
structure Trace where
  f : ℕ → Space → Space
  mp : ∀ n, MeasurePreserving (f n) law law
  stay : ∀ n x, ¬ wall (x n) → front n (f (n+1) x) = front n (f n x)

namespace Trace

theorem forward (r : Trace) {n j : ℕ} {x : Space} (h : x ∉ danger n) (hj : n ≤ j) :
    front n (r.f j x) = front n (r.f n x) := by
  induction j,hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact (shorter (r.stay j x (no_wall h hj)) hj).trans ih

def cutoff (x : Space) (hx : x ∈ safe) : ℕ := (safe_iff.mp hx).choose

open Classical in
def limit (r : Trace) (x : Space) : Space :=
  if h : x ∈ safe then (fun i => r.f (max (i+1) (cutoff x h)) x i) else x

theorem fixed (r : Trace) {n : ℕ} {x : Space} (h : x ∉ danger n) :
    front n (r.limit x) = front n (r.f n x) := by
  have hx : x ∈ safe := safe_iff.mpr ⟨n,h⟩
  have hc : x ∉ danger (cutoff x hx) := (safe_iff.mp hx).choose_spec
  apply front_eq.mpr
  intro i hi
  rw [limit,dif_pos hx]
  let m := max (i+1) (cutoff x hx)
  change r.f m x i = r.f n x i
  rcases le_total n m with hnm | hmn
  · exact front_eq.mp (r.forward h hnm) i hi
  · have he : x ∉ danger m := fun ha => hc (danger_mono (le_max_right _ _) ha)
    exact (front_eq.mp (r.forward he hmn) i (Nat.lt_of_succ_le (le_max_left _ _))).symm

open Classical in
def approx (r : Trace) (n : ℕ) (x : Space) : Space :=
  if x ∈ safe then r.f n x else x

theorem approx_meas (r : Trace) (n : ℕ) : Measurable (r.approx n) := by
  classical
  exact Measurable.ite safe_meas (r.mp n).measurable measurable_id

theorem approx_ae (r : Trace) (n : ℕ) : r.approx n =ᵐ[law] r.f n := by
  filter_upwards [safe_ae] with x hx
  simp [approx,hx]

theorem near (r : Trace) (k : ℕ) (x : Space) :
    ∀ᶠ n in atTop, front k (r.approx n x) = front k (r.limit x) := by
  by_cases hx : x ∈ safe
  · obtain ⟨m,hm⟩ := safe_iff.mp hx
    filter_upwards [eventually_ge_atTop (max k m)] with n hn
    have he : x ∉ danger n := fun h => hm (danger_mono (le_trans (le_max_right _ _) hn) h)
    rw [approx,if_pos hx]
    exact shorter (r.fixed he).symm (le_trans (le_max_left _ _) hn)
  · filter_upwards with n
    simp [approx,hx,limit]

theorem limit_meas (r : Trace) : Measurable r.limit := by
  apply measurable_of_tendsto_metrizable r.approx_meas
  apply tendsto_pi_nhds.mpr
  intro x
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [r.near (i+1) x] with n h
  exact front_eq.mp h i (by omega)

theorem limit_mp (r : Trace) : MeasurePreserving r.limit law law := by
  refine ⟨r.limit_meas,law_unique 0 ?_⟩
  intro k _ a
  rw [Measure.map_apply r.limit_meas (cell_meas a)]
  have he (n : ℕ) : law (r.approx n ⁻¹' cell a) = law (cell a) := by
    rw [← Measure.map_apply (r.approx_meas n) (cell_meas a),
        Measure.map_congr (r.approx_ae n),(r.mp n).map_eq]
  apply tendsto_nhds_unique _ (tendsto_const_nhds (x := law (cell a)) (f := atTop (α := ℕ)))
  simp_rw [← show (fun n => law (r.approx n ⁻¹' cell a)) = (fun _ : ℕ => law (cell a)) from funext he]
  apply tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop law
    (fun n => r.approx_meas n (cell_meas a))
  intro x
  filter_upwards [r.near k x] with n h
  change front k (r.approx n x) = a ↔ front k (r.limit x) = a
  rw [h]

theorem limit_inverse (r s : Trace) (hi : ∀ n x, s.f n (r.f n x) = x)
    (hp : ∀ n, Respects n (s.f n)) :
    ∀ᵐ x ∂law, s.limit (r.limit x) = x := by
  filter_upwards [safe_ae,r.limit_mp.quasiMeasurePreserving.ae safe_ae] with x h k
  obtain ⟨m,hm⟩ := safe_iff.mp h
  obtain ⟨j,hj⟩ := safe_iff.mp k
  funext i
  let n := max (max m j) (i+1)
  have hm' : m ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hj' : j ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have h1 := r.fixed (n := n) (x := x) (fun h => hm (danger_mono hm' h))
  have h2 := s.fixed (n := n) (x := r.limit x) (fun h => hj (danger_mono hj' h))
  rw [hp n h1,hi] at h2
  exact front_eq.mp h2 i (Nat.lt_of_succ_le (le_max_right _ _))

end Trace

def forth (c : Plan) : Trace where
  f n := stage c n
  mp := stage_mp c
  stay := next_front c

def back (c : Plan) : Trace where
  f n := (stage c n).symm
  mp := stage_imp c
  stay := next_back c

theorem inv_forth (c : Plan) : ∀ᵐ x ∂law, (back c).limit ((forth c).limit x) = x :=
  Trace.limit_inverse _ _ (fun n => (stage c n).symm_apply_apply)
    (fun _ => (compatible c le_rfl).2)

theorem forth_inv (c : Plan) : ∀ᵐ x ∂law, (forth c).limit ((back c).limit x) = x :=
  Trace.limit_inverse _ _ (fun n => (stage c n).apply_symm_apply)
    (fun _ => (compatible c le_rfl).1)

end Matching

#print axioms Matching.Trace.forward
#print axioms Matching.Trace.fixed
#print axioms Matching.Trace.approx_meas
#print axioms Matching.Trace.approx_ae
#print axioms Matching.Trace.near
#print axioms Matching.Trace.limit_meas
#print axioms Matching.Trace.limit_mp
#print axioms Matching.Trace.limit_inverse
#print axioms Matching.inv_forth
#print axioms Matching.forth_inv
