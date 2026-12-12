import EpiPowers

/-!
# Recovering colour and parent from an abstract group homomorphism

No continuity is assumed. Integral approximants transport the defining
two-term relation to every output coordinate, even when the parent and
the given vertex coincide.
-/

noncomputable section
namespace OnePrime
open Finsupp

variable {p : ℕ} [Fact p.Prime] {V W : Type}
variable {R : Budget p} {u : Key p} {A : Frame V} {B : Frame W}

theorem slope_int (u : Key p) (A : Frame V) (i : V) : ‖slope u A i‖ ≤ 1 := by
  have hc : ‖(A.colour i : ℚ_[p])‖ ≤ 1 := by
    simpa using padicNormE.norm_int_le_one (p:=p) (A.colour i : ℤ)
  refine le_trans (padicNormE.nonarchimedean u.t _) (max_le u.unitBall ?_)
  rw [norm_mul,norm_pow]
  exact mul_le_one₀ hc (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) u.unitBall)

theorem base_multiple (R : Budget p) (u : Key p) (A : Frame V) (i : V) (a : ℕ) :
    phi R u A (a • base R u A i) = single i (a:ℚ_[p]) := by
  rw [map_nsmul,phi_base,Finsupp.smul_single,nsmul_eq_mul,mul_one]

theorem carry (h : group R u A →+ group R u B) (i : V) (j : W) :
    phi R u B (h (mark R u A i)) j =
      slope u A i * phi R u B (h (base R u A i)) j +
      u.t^5 * phi R u B (h (base R u A (A.parent i))) j := by
  apply sub_eq_zero.mp
  apply vanishes
  intro n
  obtain ⟨a,ha⟩ := approx (slope_int u A i) n
  obtain ⟨b,hb⟩ := approx (x := u.t^5) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) u.unitBall) n
  let delta := mark R u A i - (a • base R u A i + b • base R u A (A.parent i))
  have small : Small n (phi R u A delta) := by
    dsimp only [delta]
    rw [map_sub,map_add,phi_mark,base_multiple,base_multiple,add_sub_add_comm,
      ← single_sub,← single_sub]
    exact (Small.singleton _ ha).add (Small.singleton _ hb)
  have hd := contract h small j
  have e := hd.sub ((ha.times (Integral.atIndex (phi_int R u B (h (base R u A i))) j)).add
    (hb.times (Integral.atIndex (phi_int R u B (h (base R u A (A.parent i)))) j)))
  simp only [delta,map_sub,map_add,map_nsmul,sub_apply,add_apply,Finsupp.smul_apply,
    nsmul_eq_mul] at e
  convert e using 1
  ring

theorem read_row (h : group R u A →+ group R u B) (i : V) (j : W) :
    (h (base R u A i)).val.2 j = 0 ∧
    (h (mark R u A i)).val.2 j = (h (base R u A i)).val.1 j ∧
    (B.colour j:ℚ) * (h (mark R u A i)).val.2 j =
      (A.colour i:ℚ) * (h (base R u A i)).val.1 j ∧
    mapDomain B.parent (h (mark R u A i)).val.2 j =
      (h (base R u A (A.parent i))).val.1 j := by
  have c := carry h i j
  simp only [phi,AddMonoidHom.comp_apply,AddSubgroup.coe_subtype,signal_at] at c
  apply read_packet u (a' := (h (base R u A (A.parent i))).val.1 j)
    (s := (h (mark R u A i)).val.1 j)
    (d := mapDomain B.parent (h (base R u A i)).val.2 j)
    (b' := (h (base R u A (A.parent i))).val.2 j)
    (d' := mapDomain B.parent (h (base R u A (A.parent i))).val.2 j)
  rw [c,slope,Rat.cast_natCast]
  ring

def recover (h : group R u A →+ group R u B) : Matrix A B where
  row i := (h (base R u A i)).val.1
  colour i j ne := by
    obtain ⟨_,e,t,_⟩ := read_row h i j
    rw [e] at t
    exact_mod_cast mul_right_cancel₀ ne t
  parent i := by
    have e : (h (mark R u A i)).val.2 = (h (base R u A i)).val.1 :=
      Finsupp.ext fun j => (read_row h i j).2.1
    rw [← e]
    exact Finsupp.ext fun j => (read_row h i j).2.2.2

theorem read_base (h : group R u A →+ group R u B) (i : V) :
    phi R u B (h (base R u A i)) = scalar p ((recover h).row i) := by
  have e : (h (base R u A i)).val = ((recover h).row i,0) :=
    Prod.ext rfl (Finsupp.ext fun j => (read_row h i j).1)
  change signal u B (h (base R u A i)).val = _
  rw [e,signal_base]

end OnePrime

#print axioms OnePrime.carry
#print axioms OnePrime.read_row
#print axioms OnePrime.read_base
