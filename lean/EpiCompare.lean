import EpiPrime

/-!
# Recovering two operators from three odd powers of one scalar

At a target vertex, a is the constant, b the marked coefficient, c the
colour and d the sum coming from children. The same formula is used for
all vertices including the root, whose parent is the root.
-/

noncomputable section
namespace OnePrime
open Polynomial
variable {p : ℕ} [Fact p.Prime]

def packet (a b c d : ℚ) : ℚ[X] :=
  C a + C b * X + C (c*b) * X^3 + C d * X^5

def value (u : Key p) (a b c d : ℚ) : ℚ_[p] :=
  a + (b : ℚ_[p]) * u.t + ((c*b : ℚ) : ℚ_[p]) * u.t^3 + (d : ℚ_[p]) * u.t^5

theorem evaluate (u : Key p) (a b c d : ℚ) :
    aeval u.t (packet a b c d) = value u a b c d := by
  simp [value,packet]

theorem read_packet (u : Key p) {c r a b d a' b' d' s m l : ℚ}
    (h : value u s m c l =
      value u a b c d * u.t + (r : ℚ_[p]) * value u a b c d * u.t^3 +
        value u a' b' c d' * u.t^5) :
    b = 0 ∧ m = a ∧ c * m = r * a ∧ l = a' := by
  have H : packet s m c l =
      packet a b c d * X + C r * packet a b c d * X^3 + packet a' b' c d' * X^5 := by
    apply u.separates
    simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,evaluate]
    exact h
  have e (i : ℕ) := congrArg (fun P : ℚ[X] => P.coeff i) H
  refine ⟨?_,?_,?_,?_⟩
  · simpa [packet,coeff_mul_X_pow',coeff_C,coeff_X_pow,coeff_C_mul] using (e 2).symm
  · simpa [packet,coeff_mul_X_pow',coeff_C,coeff_X_pow,coeff_C_mul] using e 1
  · simpa [packet,coeff_mul_X_pow',coeff_C,coeff_X_pow,coeff_C_mul] using e 3
  · simpa [packet,coeff_mul_X_pow',coeff_C,coeff_X_pow,coeff_C_mul] using e 5

end OnePrime

#print axioms OnePrime.evaluate
#print axioms OnePrime.read_packet
