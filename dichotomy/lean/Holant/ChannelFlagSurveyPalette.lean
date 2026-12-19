import Holant.ChannelFlagTileReduction
import Holant.ChannelFlagPriced

/-!
# Fine tuples use the same finite tests as the one-port marginals

For a fine row set the dual pairing is the sum of the squared absolute
values of its entries. This is one of the original bounded sums. A
separate exceptional set of residue characteristics is unnecessary.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace Holant.Channel.Filtration.Physical
open Matrix Finset Controlled
open scoped Classical ComplexOrder

variable {k R D : Type} [Field k] [Fintype R] [DecidableEq R]
    [Fintype D] [DecidableEq D] {E : R → Format D} {A : Fine E}
    {s : R → Bool} {f d : Local.Data ℂ R D}

omit [Fintype D] [Fintype R] [DecidableEq R] in
theorem Tile.live (P : Tile A ℂ) (hr : P.Represents s f d) :
    ∃ z,f (A.row z) ≠ 0 := by
  obtain ⟨u,_,hu⟩ := exists_ne_zero_of_sum_ne_zero P.flat.mass
  have hf : P.f u ≠ 0 := right_ne_zero_of_mul hu
  let a : ∀ j,P.Src j := fun j => Classical.choice (P.ns j)
  let b : ∀ j,P.Dst j := fun j => (P.M j).matching.choose (a j)
  have hp : ∏ j,(P.M j).val (b j) (a j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => (P.M j).matching.choose_spec (a j)
  exact ⟨(P.pack s).symm (u,a,b),(hr false (u,a,b)).trans_ne (mul_ne_zero hf hp)⟩

variable [Nonempty D]
    {v : Descent.Place k} {b : ℕ} {M : Finset ℂ}

theorem Fine.survive (A : Fine E) (hv : Large v D b M) (hb : Fintype.card R ≤ b)
    {h l : Local.Data v.A R D}
    (he : v.A.subtype ∘ l = Local.adj (v.A.subtype ∘ h))
    (hm : Local.EntryPalette M (v.A.subtype ∘ h))
    (hn : ∃ z,(v.A.subtype ∘ h) (A.row z) ≠ 0) :
    v.reduce (A.mass h l) ≠ 0 := by
  let x : A.Word → ℂ := fun z => (h (A.row z) : ℂ)
  have hx : x ≠ 0 := by
    obtain ⟨t,ht⟩ := hn
    exact fun e => ht (congrFun e t)
  have e : v.A.subtype (A.mass h l) = star x ⬝ᵥ x := by
    simp only [mass,map_sum,map_mul,dotProduct,Pi.star_apply]
    exact sum_congr rfl fun t _ => congrArg (· * x t) (congrFun he (A.row t))
  have hc : Fintype.card A.Word ≤ Fintype.card D ^ b := by
    apply (Fintype.card_le_of_embedding A.row).trans
    rw [Fintype.card_fun]
    exact Nat.pow_le_pow_right Fintype.card_pos hb
  have hL : v.A.subtype (A.mass h l) ∈ Spectra.margins D b M := by
    rw [e]
    refine Spectra.sum_mem (fun t => ?_) hc
    obtain ⟨a,ha,ht⟩ := hm (A.row t)
    refine ⟨a * x t,ht,?_⟩
    change a * x t * star (a * x t) = star (x t) * x t
    rw [star_mul]
    calc
      _ = star a * a * (star (x t) * x t) := by ring
      _ = _ := by rw [ha,one_mul]
  exact (v.unit_iff _).mpr (hv.scans _ (.inl (.inl hL))
    (e.trans_ne (dotProduct_star_self_eq_zero.not.mpr hx)))

end Holant.Channel.Filtration.Physical
