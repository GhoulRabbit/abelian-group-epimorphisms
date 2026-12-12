import EpiFrame
import Mathlib.Tactic.Abel

/-!
# A triangular difference basis over arbitrary additive groups

The number of successors is unrestricted. A height bound is needed only
on the finite set of coefficients at issue.
-/

noncomputable section
namespace OnePrime
open Finsupp

structure Differences {V W : Type} (f : V → W) (D : Type) where
  rep : W → V
  left : D → V
  right : D → V
  age : D → ℕ
  section_eq : ∀ j, f (rep j) = j
  covers : ∀ i, rep (f i) ≠ i → ∃ d, left d = i
  faithful : Function.Injective left
  same : ∀ d, f (right d) = f (left d)
  earlier : ∀ d e, right d = left e → age e < age d

namespace Differences
variable {V W D M : Type} {f : V → W} [AddCommGroup M] (S : Differences f D)

def diff : (D →₀ M) →+ V →₀ M := push S.left - push S.right

theorem apply_diff (x : D →₀ M) :
    S.diff x = mapDomain S.left x - mapDomain S.right x := rfl

theorem basis_vector (d : D) (a : M) :
    S.diff (single d a) = single (S.left d) a - single (S.right d) a := by
  rw [apply_diff,mapDomain_single,mapDomain_single]

theorem gone (x : D →₀ M) : mapDomain f (S.diff x) = 0 := by
  change push f _ = 0
  rw [apply_diff,map_sub,push_apply,push_apply,← mapDomain_comp,← mapDomain_comp]
  have h : f ∘ S.right = f ∘ S.left := funext S.same
  rw [h,sub_self]

theorem reflect {P : M → Prop} (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    {x : D →₀ M} (h : ∀ i, P (S.diff x i)) : ∀ d, P (x d) := by
  classical
  by_contra! bad
  obtain ⟨b,hb⟩ := bad
  have n : (x.support.filter fun d => ¬ P (x d)).Nonempty := by
    refine ⟨b,Finset.mem_filter.mpr ⟨mem_support_iff.mpr ?_,hb⟩⟩
    intro z
    exact hb (z.symm ▸ zero)
  obtain ⟨d,hd,maximal⟩ := Finset.exists_max_image _ S.age n
  apply (Finset.mem_filter.mp hd).2
  have good : P (mapDomain S.right x (S.left d)) := by
    rw [mapDomain,sum_apply,sum]
    apply Finset.sum_induction _ _ add zero
    intro e he
    by_cases eq : S.right e = S.left d
    · rw [eq,single_eq_same]
      by_contra bad'
      exact (not_lt.mpr (maximal e (Finset.mem_filter.mpr ⟨he,bad'⟩))) (S.earlier e d eq)
    · rw [single_eq_of_ne eq]
      exact zero
  have a := add _ _ (h (S.left d)) good
  rwa [apply_diff,sub_apply,mapDomain_apply S.faithful,sub_add_cancel] at a

theorem injective : Function.Injective (S.diff : (D →₀ M) →+ V →₀ M) := by
  intro x y e
  have h : S.diff (x-y) = 0 := by rw [map_sub,e,sub_self]
  apply sub_eq_zero.mp
  exact Finsupp.ext (S.reflect (x := x-y) (P := (· = (0:M))) rfl
    (by intro a b ha hb; rw [ha,hb,zero_add]) (fun i => by change S.diff (x-y) i = 0; rw [h]; rfl))

theorem expand (a : M) (d : D) : ∃ x : D →₀ M,
    S.diff x = single (S.left d) a - single (S.rep (f (S.left d))) a := by
  induction d using WellFounded.induction (measure S.age).wf with
  | h d ih =>
    by_cases t : S.rep (f (S.right d)) = S.right d
    · refine ⟨single d a,?_⟩
      rw [basis_vector,← S.same,t]
    · obtain ⟨e,he⟩ := S.covers _ t
      obtain ⟨x,hx⟩ := ih e (S.earlier _ _ he.symm)
      refine ⟨single d a + x,?_⟩
      rw [map_add,basis_vector,hx,he,S.same]
      abel

theorem decompose (z : V →₀ M) :
    ∃ x : D →₀ M, S.diff x = z - mapDomain S.rep (mapDomain f z) := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add a b ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x+y,by rw [map_add,hx,hy,mapDomain_add,mapDomain_add]; abel⟩
  | single i a =>
    rw [mapDomain_single,mapDomain_single]
    by_cases e : S.rep (f i) = i
    · exact ⟨0,by rw [e,map_zero,sub_self]⟩
    · obtain ⟨d,hd⟩ := S.covers _ e
      rw [← hd]
      exact S.expand _ d

theorem onto_kernel {z : V →₀ M} (h : mapDomain f z = 0) :
    ∃ x : D →₀ M, S.diff x = z := by
  obtain ⟨x,hx⟩ := S.decompose z
  exact ⟨x,by simpa [h] using hx⟩

end Differences
end OnePrime

#print axioms OnePrime.Differences.reflect
#print axioms OnePrime.Differences.injective
#print axioms OnePrime.Differences.onto_kernel
