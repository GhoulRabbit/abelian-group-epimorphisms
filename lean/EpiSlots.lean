import EpiChains
import Mathlib.Logic.Denumerable

/-!
# Enumerating the segments left after representatives are removed

A real tuple in the range is represented by its real preimage. All other
vertices have an even-numbered tip as representative. A chain therefore
loses at most its first vertex, and all odd copies remain intact.
-/

noncomputable section
namespace OnePrime
open scoped Classical

variable (H : Reln) (f : ℕ → ℕ)

def rep (w : Node) : Node :=
  if a : ∃ xs, realNode (xs.map f) = w then realNode a.choose else tip H w

theorem rep_image (w : Node) : extend H f (rep H f w) = w := by
  rw [rep]
  split
  next h => exact h.choose_spec
  next h =>
    apply extend_tip
    intro e
    exact h ⟨[],e.symm⟩

theorem rep_real (inj : Function.Injective f) (xs : List ℕ) :
    rep H f (extend H f (realNode xs)) = realNode xs := by
  rw [rep]
  split
  next h =>
    apply congrArg realNode
    apply List.map_injective_iff.mpr inj
    exact Sum.inl.inj h.choose_spec
  next h => exact (h ⟨xs,rfl⟩).elim

def selected (v : Node) := rep H f (extend H f v) = v

theorem selected_extra {t : List ℕ} {a r k : ℕ} (e : selected H f (extra t a r k)) :
    a = 0 ∧ ∃ l, k = 2*l := by
  unfold selected rep at e
  split at e
  · contradiction
  next =>
    have h := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj e)).2)
    exact ⟨h.1.symm,_,(Prod.mk.inj h.2).2.symm⟩

abbrev TapeId := List ℕ × ℕ × ℕ

def skip (v : TapeId) : ℕ :=
  if selected H f (extra v.1 0 v.2.1 v.2.2) then 1 else 0

def Slot (t : List ℕ) (b : ℕ) := {v : TapeId //
  v.1.drop (skip H f v) = t ∧ v.2.1 = skip H f v + b}

theorem skip_odd (t : List ℕ) (b j : ℕ) : skip H f (t,b,2*j+1) = 0 := by
  unfold skip
  apply if_neg
  intro sel
  obtain ⟨l,e⟩ := (selected_extra H f sel).2
  change 2*j+1 = 2*l at e
  omega

theorem slots_infinite (t : List ℕ) (b : ℕ) : Infinite (Slot H f t b) := by
  let u : ℕ → Slot H f t b := fun j => ⟨(t,b,2*j+1),by simp [skip_odd]⟩
  apply Infinite.of_injective u
  intro j k e
  have h : 2*j+1 = 2*k+1 := congrArg (fun z : Slot H f t b => z.val.2.2) e
  omega

def book (t : List ℕ) (b : ℕ) : ℕ ≃ Slot H f t b := by
  letI : Infinite (Slot H f t b) := slots_infinite H f t b
  letI : Encodable (Slot H f t b) := by unfold Slot; infer_instance
  letI := Denumerable.ofEncodableOfInfinite (Slot H f t b)
  exact (Denumerable.eqv _).symm

def slot (t : List ℕ) (b j : ℕ) : TapeId := (book H f t b j).val

theorem slot_tape (t : List ℕ) (b j : ℕ) :
    (slot H f t b j).1.drop (skip H f (slot H f t b j)) = t :=
  (book H f t b j).property.1

theorem slot_length (t : List ℕ) (b j : ℕ) :
    (slot H f t b j).2.1 = skip H f (slot H f t b j) + b :=
  (book H f t b j).property.2

theorem read_slot (t : List ℕ) (b j k : ℕ)
    (h : slot H f t b j = slot H f t b k) : j = k :=
  (book H f t b).injective (Subtype.ext h)

end OnePrime

#print axioms OnePrime.rep_image
#print axioms OnePrime.rep_real
#print axioms OnePrime.slots_infinite
