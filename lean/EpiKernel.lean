import EpiChainSignals
import EpiReduction

/-!
# A single kernel for every positive instance

The common group is defined on finite chains alone. It is independent of
both input relations. Its inclusion in the source is an integral change
of basis on the two direct sums and on the p-adic signals.
-/

noncomputable section
namespace OnePrime
open Finsupp

variable {p : ℕ} [Fact p.Prime]

def common (R : Budget p) (u : Key p) : AddSubgroup (Pair Places) where
  carrier := {x | Safe R x ∧ Integral (chainSignal u x)}
  zero_mem' := by
    refine ⟨⟨fun _ => R.allowed.zero_mem,fun _ => R.allowed.zero_mem⟩,?_⟩
    rw [map_zero]
    exact Small.zero _
  add_mem' := by
    intro a b ha hb
    refine ⟨⟨fun i => R.allowed.add_mem (ha.1.1 i) (hb.1.1 i),
      fun i => R.allowed.add_mem (ha.1.2 i) (hb.1.2 i)⟩,?_⟩
    rw [map_add]
    exact Small.add ha.2 hb.2
  neg_mem' := by
    intro a ha
    refine ⟨⟨fun i => R.allowed.neg_mem (ha.1.1 i),
      fun i => R.allowed.neg_mem (ha.1.2 i)⟩,?_⟩
    rw [map_neg]
    exact fun i => (ha.2 i).neg

namespace Differences
variable {V W D M : Type} {g : V → W} (S : Differences g D)

theorem check_iff [AddCommGroup M] {P : M → Prop} (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b)) (sub : ∀ a b, P a → P b → P (a-b))
    (x : D →₀ M) : (∀ i, P (S.diff x i)) ↔ ∀ d, P (x d) := by
  refine ⟨S.reflect zero add,?_⟩
  intro h i
  exact sub _ _ (push_mem zero add S.left x h i) (push_mem zero add S.right x h i)

omit [Fact p.Prime] in
theorem respects_budget (R : Budget p) (x : Pair D) :
    Safe R (S.both x) ↔ Safe R x := by
  have e := S.check_iff (P := (· ∈ R.allowed)) R.allowed.zero_mem
    (fun _ _ => R.allowed.add_mem) (fun _ _ => R.allowed.sub_mem)
  exact and_congr (e x.1) (e x.2)

theorem preserves (z : D →₀ ℚ_[p]) : Integral (S.diff z) ↔ Integral z :=
  S.check_iff (P := tiny 0) (by simp [tiny]) (fun _ _ => tiny.add) (fun _ _ => tiny.sub) z

theorem both_injective : Function.Injective S.both := by
  intro x y h
  exact Prod.ext (S.injective (congrArg Prod.fst h)) (S.injective (congrArg Prod.snd h))

theorem both_onto {z : Pair V} (e : shove g z = 0) : ∃ x : Pair D, S.both x = z := by
  obtain ⟨x,hx⟩ := S.onto_kernel (z := z.1) (congrArg Prod.fst e)
  obtain ⟨y,hy⟩ := S.onto_kernel (z := z.2) (congrArg Prod.snd e)
  exact ⟨(x,y),Prod.ext hx hy⟩

theorem gone_both (x : Pair D) : shove g (S.both x) = 0 :=
  Prod.ext (S.gone x.1) (S.gone x.2)

end Differences

variable (R : Budget p) (u : Key p) {G H : Reln} {f : ℕ → ℕ}

theorem both_mem (h : Embeds G H f) (x : Pair Places) :
    (pairs H f h.inj).both x ∈ model R u G ↔ x ∈ common R u := by
  change Safe R ((pairs H f h.inj).both x) ∧
    Integral (signal u (diagram G) ((pairs H f h.inj).both x)) ↔ _
  rw [Differences.respects_budget,signal_diff u h,Differences.preserves]
  rfl

def includeKernel (h : Embeds G H f) :
    common R u →+ (send R u (respects_extend h)).ker where
  toFun x := ⟨⟨(pairs H f h.inj).both x.val,(both_mem R u h x.val).mpr x.property⟩,
    AddMonoidHom.mem_ker.mpr (Subtype.ext ((pairs H f h.inj).gone_both x.val))⟩
  map_add' x y := Subtype.ext (Subtype.ext (map_add (pairs H f h.inj).both x.val y.val))
  map_zero' := Subtype.ext (Subtype.ext (map_zero (pairs H f h.inj).both))

def uniformKernel (h : Embeds G H f) : common R u ≃+ (send R u (respects_extend h)).ker :=
  AddEquiv.ofBijective (includeKernel R u h) (by
    constructor
    · intro x y e
      exact Subtype.ext ((pairs H f h.inj).both_injective
        (congrArg (fun z => z.val.val) e))
    · intro z
      have e : shove (extend H f) z.val.val = 0 :=
        congrArg Subtype.val (AddMonoidHom.mem_ker.mp z.property)
      obtain ⟨x,hx⟩ := (pairs H f h.inj).both_onto e
      have good : x ∈ common R u := (both_mem R u h x).mp (hx.symm ▸ z.val.property)
      exact ⟨⟨x,good⟩,Subtype.ext (Subtype.ext hx)⟩)

theorem fixed_kernel (G H : Reln) : (∃ f, Embeds G H f) ↔
    ∃ h : model R u G →+ model R u H, Function.Surjective h ∧ Nonempty (common R u ≃+ h.ker) := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨send R u (respects_extend hf),
      send_surjective R u (respects_extend hf) (extend_onto H f),⟨uniformKernel R u hf⟩⟩
  · rintro ⟨h,onto,_⟩
    exact (reduction R u G H).mpr ⟨h,onto⟩

end OnePrime

#print axioms OnePrime.Differences.both_onto
#print axioms OnePrime.both_mem
#print axioms OnePrime.uniformKernel
#print axioms OnePrime.fixed_kernel
