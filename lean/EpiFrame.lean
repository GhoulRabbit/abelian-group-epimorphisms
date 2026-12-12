import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Finsupp.SMul
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Rat.Defs

/-!
# Finitely supported transport on a coloured parent system

Colours are natural numbers. The root, when present, has itself as parent.
No local finiteness of the fibres of the parent map is needed.
-/

noncomputable section
namespace OnePrime
open Finsupp

structure Frame (V : Type) where
  colour : V → ℕ
  parent : V → V

abbrev Vec (V : Type) := V →₀ ℚ
abbrev Pair (V : Type) := Vec V × Vec V

variable {V W : Type} {A : Frame V} {B : Frame W}

structure Respects (A : Frame V) (B : Frame W) (f : V → W) : Prop where
  paint : ∀ i, B.colour (f i) = A.colour i
  next : ∀ i, B.parent (f i) = f (A.parent i)

def push {M : Type} [AddCommMonoid M] (f : V → W) : (V →₀ M) →+ W →₀ M :=
  mapDomain.addMonoidHom f

@[simp] theorem push_apply {M : Type} [AddCommMonoid M] (f : V → W) (x : V →₀ M) :
    push f x = mapDomain f x := rfl

theorem push_mem {M : Type} [AddCommMonoid M] {P : M → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b)) (f : V → W) (x : V →₀ M)
    (h : ∀ v, P (x v)) (i : W) : P (mapDomain f x i) := by
  classical
  rw [mapDomain,sum_apply,sum]
  apply Finset.sum_induction _ _ add zero
  intro j _
  by_cases t : f j = i
  · rw [t,single_eq_same]
    exact h j
  · rw [single_eq_of_ne t]
    exact zero

theorem lift_nonzero {M : Type} [AddCommMonoid M] {x : V →₀ M} {i : W} {f : V → W}
    (h : mapDomain f x i ≠ 0) : ∃ j, f j = i ∧ x j ≠ 0 := by
  classical
  by_contra! bad
  apply h
  rw [mapDomain,sum_apply,sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases t : f j = i
  · rw [t,single_eq_same,bad j t]
  · exact single_eq_of_ne t

def shove (f : V → W) : Pair V →+ Pair W :=
  ((push f).comp (AddMonoidHom.fst _ _)).prod ((push f).comp (AddMonoidHom.snd _ _))

@[simp] theorem shove_l (f : V → W) (x : Pair V) : (shove f x).1 = mapDomain f x.1 := rfl
@[simp] theorem shove_r (f : V → W) (x : Pair V) : (shove f x).2 = mapDomain f x.2 := rfl

theorem shove_section {f : V → W} {g : W → V} (s : Function.RightInverse g f) (y : Pair W) :
    shove f (shove g y) = y := by
  have h : f ∘ g = id := funext s
  apply Prod.ext <;> simp only [shove_l,shove_r,← mapDomain_comp,h,mapDomain_id]

theorem parent_natural {f : V → W} (h : Respects A B f) (x : Vec V) :
    mapDomain B.parent (mapDomain f x) = mapDomain f (mapDomain A.parent x) := by
  rw [← mapDomain_comp,← mapDomain_comp]
  exact congrArg (fun l => mapDomain l x) (funext h.next)

/-- A rational map on basis vectors which intertwines colour and parent. -/
structure Matrix (A : Frame V) (B : Frame W) where
  row : V → Vec W
  colour : ∀ i j, row i j ≠ 0 → B.colour j = A.colour i
  parent : ∀ i, mapDomain B.parent (row i) = row (A.parent i)

theorem Matrix.child (H : Matrix A B) (i : V) {j : W} (a : H.row (A.parent i) j ≠ 0) :
    ∃ k, B.parent k = j ∧ H.row i k ≠ 0 := by
  rw [← H.parent] at a
  exact lift_nonzero a

end OnePrime

#print axioms OnePrime.push_mem
#print axioms OnePrime.lift_nonzero
#print axioms OnePrime.Matrix.child
