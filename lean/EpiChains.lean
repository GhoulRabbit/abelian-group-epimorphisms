import EpiTuples

/-!
# A surjective extension by finite chains

The choice at the tip remains valid all along its chain. Even-numbered
tips already cover the target. The unused copies allow a uniform kernel.
-/

noncomputable section
namespace OnePrime
open Encodable
open scoped Classical

def track (H : Reln) (w : Node) :=
  (List.range (depth w)).map fun j => colour H (parent^[j] w) - 1

theorem track_colour (H : Reln) (w : Node) (a : ℕ) (lt : a < depth w) :
    (track H w).getD a 0 + 1 = colour H (parent^[a] w) := by
  have ne : colour H (parent^[a] w) ≠ 0 := by
    rw [Ne,colour_zero,← depth_zero,climb]
    omega
  rw [List.getD_eq_getElem?_getD,track,List.getElem?_map,List.getElem?_range lt]
  change colour H (parent^[a] w) - 1 + 1 = _
  omega

def address (k : ℕ) : Node := (decode (k/2) : Option Node).getD root

theorem address_encode (w : Node) : address (2 * encode w) = w := by
  simp [address,encodek]

def Fits (H : Reln) (t : List ℕ) (d k : ℕ) :=
  depth (address k) = d ∧ track H (address k) = t

def extend (H : Reln) (f : ℕ → ℕ) : Node → Node
  | .inl xs => realNode (xs.map f)
  | .inr (t,a,r,k) =>
    if Fits H t (a+r+1) k then parent^[a] (address k) else extra t a r 0

theorem extend_colour {G H : Reln} {f : ℕ → ℕ} (h : Embeds G H f) (v : Node) :
    colour H (extend H f v) = colour G v := by
  rcases v with (_|⟨i,xs⟩)|⟨t,a,r,k⟩
  · rfl
  · change encode (table H ((i::xs).map f)) + 1 = encode (table G (i::xs)) + 1
    rw [match_table h]
  · rw [extend]
    split
    next fit =>
      change _ = t.getD a 0 + 1
      rw [← fit.2,track_colour H _ a (by rw [fit.1]; omega)]
    · rfl

theorem extend_parent (H : Reln) (f : ℕ → ℕ) (v : Node) :
    parent (extend H f v) = extend H f (parent v) := by
  rcases v with (_|⟨i,xs⟩)|⟨t,a,(_|r),k⟩
  · rfl
  · rfl
  · rw [extend]
    split
    next fit =>
      change parent _ = root
      rw [← Function.iterate_succ_apply' parent a,← depth_zero,climb,fit.1]
      omega
    · rfl
  · rw [extend,parent]
    change _ = extend H f (.inr (t,a+1,r,k))
    rw [extend,show a + 1 + r + 1 = a + (r+1) + 1 by omega]
    split
    · rw [Function.iterate_succ_apply']
    · rfl

theorem respects_extend {G H : Reln} {f : ℕ → ℕ} (h : Embeds G H f) :
    Respects (diagram G) (diagram H) (extend H f) :=
  ⟨extend_colour h,extend_parent H f⟩

def tip (H : Reln) (w : Node) :=
  extra (track H w) 0 (depth w - 1) (2 * encode w)

theorem extend_tip (H : Reln) (f : ℕ → ℕ) {w : Node} (ne : w ≠ root) :
    extend H f (tip H w) = w := by
  have pos : depth w ≠ 0 := by rwa [Ne,depth_zero]
  have ok : Fits H (track H w) (0 + (depth w - 1) + 1) (2 * encode w) := by
    rw [Fits,address_encode]
    exact ⟨by omega,rfl⟩
  rw [tip,extra,extend,if_pos ok,address_encode]
  rfl

theorem extend_onto (H : Reln) (f : ℕ → ℕ) : Function.Surjective (extend H f) := by
  intro w
  by_cases h : w = root
  · subst w; exact ⟨root,rfl⟩
  · exact ⟨tip H w,extend_tip H f h⟩

end OnePrime

#print axioms OnePrime.respects_extend
#print axioms OnePrime.extend_tip
#print axioms OnePrime.extend_onto
