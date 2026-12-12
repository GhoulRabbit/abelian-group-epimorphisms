import EpiContinuity

/-!
# No output coordinate is invisible on all constant vectors

Approximate a signal by a finite sum of multiples of the bases. The
argument works at every precision and in arbitrary cardinality.
-/

noncomputable section
namespace OnePrime
open Finsupp
variable {p : ℕ} [Fact p.Prime] {V W : Type}
variable {R : Budget p} {u : Key p} {A : Frame V} {B : Frame W}

theorem dense_bases {L : Type} [AddCommGroup L] (f : group R u A →+ L)
    (zero : ∀ i, f (base R u A i) = 0) (n : ℕ) (w : V →₀ ℚ_[p]) (hw : Integral w) :
    ∃ z : group R u A, f z = 0 ∧ Small n (w - phi R u A z) := by
  induction w using Finsupp.induction with
  | zero =>
    refine ⟨0,map_zero _,?_⟩
    rw [map_zero,sub_zero]
    exact Small.zero _
  | single_add i c w a _ ih =>
    have h0 : w i = 0 := by simpa only [mem_support_iff,not_not] using a
    have hc : ‖c‖ ≤ 1 := by simpa [h0] using Integral.atIndex hw i
    have hrest : Integral w := by
      intro j
      by_cases e : i = j
      · subst j; rw [h0]; exact Small.zero (V := V) 0 i
      · simpa only [add_apply,single_eq_of_ne e,zero_add] using hw j
    obtain ⟨z,hz,ez⟩ := ih hrest
    obtain ⟨k,hk⟩ := approx hc n
    refine ⟨k • base R u A i + z,?_,?_⟩
    · rw [map_add,map_nsmul,zero,hz,smul_zero,zero_add]
    · rw [map_add,base_multiple,add_sub_add_comm,← single_sub]
      exact (Small.singleton _ hk).add ez

theorem invisible (h : group R u A →+ group R u B) (j : W)
    (zero : ∀ i, (recover h).row i j = 0) (x : group R u A) :
    phi R u B (h x) j = 0 := by
  let f : group R u A →+ ℚ_[p] := (Finsupp.applyAddHom j).comp ((phi R u B).comp h)
  have e (i : V) : f (base R u A i) = 0 := by
    change phi R u B (h (base R u A i)) j = 0
    rw [read_base,scalar_apply,zero,Rat.cast_zero]
  apply vanishes
  intro n
  obtain ⟨z,hz,ez⟩ := dense_bases f e n _ (phi_int R u A x)
  change phi R u B (h z) j = 0 at hz
  rw [← map_sub] at ez
  have b := contract h ez j
  rwa [map_sub,map_sub,sub_apply,hz,sub_zero] at b

theorem reached (h : group R u A →+ group R u B) (onto : Function.Surjective h) (j : W) :
    ∃ i, (recover h).row i j ≠ 0 := by
  by_contra! bad
  obtain ⟨x,hx⟩ := onto (base R u B j)
  have e := invisible h j bad x
  rw [hx,phi_base,single_eq_same] at e
  exact one_ne_zero e

end OnePrime

#print axioms OnePrime.dense_bases
#print axioms OnePrime.invisible
#print axioms OnePrime.reached
