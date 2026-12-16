import Holant.SpecializationSynchronized
import Holant.ChannelDefect

/-!
# Specializing a normalized channel without changing its supports

The normalizations and the two inclusions are specialized together.
Invertibility of the two positive semidefinite Gram matrices suffices
to retain faithfulness.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Channel Filter Matrix
open scoped ComplexOrder MatrixOrder
variable {X Y Z L K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L] [Fintype K]

def family (k : Index) (V : K → Matrix X Y ℂ) := fun u => entry k (V u)

theorem family_adj (V : K → Matrix X Y ℂ) :
    ∀ᶠ k in along, family k (adj V) = adj (family k V) := by
  filter_upwards [eventually_all.mpr (fun u => entry_adj (V u))] with k e
  exact funext e

theorem family_choi (V : K → Matrix X Y ℂ) :
    ∀ᶠ k in along, entry k (choi V) = choi (family k V) := by
  apply entry_eq
  intro i j
  apply Tracks.sum
  intro u
  exact (Tracks.own (V u i.1 i.2)).mul (Tracks.own (V u j.1 j.2)).conj

theorem family_norm {V : K → Matrix X Y ℂ} (h : trace (choi V) = 1) :
    ∀ᶠ k in along, trace (choi (family k V)) = 1 := by
  have g : Tracks (trace (choi V)) (fun k => trace (entry k (choi V))) :=
    sub_sum (fun i => choi V i i)
  filter_upwards [family_choi V,g,sub_one] with k e a b
  rw [h,b,e] at a
  exact a.symm

theorem family_embed (A : Matrix X Z ℂ) (B : Matrix Y L ℂ) (W : K → Matrix Z L ℂ) :
    ∀ᶠ k in along, family k (Channel.embed A B W) = Channel.embed (entry k A) (entry k B) (family k W) := by
  filter_upwards [entry_adj B,eventually_all.mpr (fun i => entry_mul A (W i)),
    eventually_all.mpr (fun i => entry_mul (A * W i) Bᴴ)] with k h a b
  funext i
  exact (b i).trans (by rw [a i,h];rfl)

theorem family_sigma [DecidableEq Y] (V : K → Matrix X Y ℂ) :
    ∀ᶠ k in along, entry k (sigma V) = sigma (family k V) := by
  filter_upwards [entry_sum (fun i => V i * (V i)ᴴ),
    eventually_all.mpr (fun i => entry_mul (V i) (V i)ᴴ),
    eventually_all.mpr (fun i => entry_adj (V i))] with k e a b
  simp only [sigma,applyK,Matrix.mul_one,e]
  exact Finset.sum_congr rfl (fun i _ => (a i).trans (by rw [b i];rfl))

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq L]

theorem family_faithful {V : K → Matrix X Y ℂ} (h : (sigma V).PosDef) :
    ∀ᶠ k in along, (sigma (family k V)).PosDef := by
  filter_upwards [entry_unit h.isUnit,family_sigma V] with k a b
  exact (sigma_pos _).posDef_iff_isUnit.mpr (b ▸ a)

theorem family_supported {V : K → Matrix X Y ℂ} (h : Supported V) :
    ∀ᶠ k in along, Supported (family k V) := by
  filter_upwards [family_faithful h.source,family_faithful h.target,family_adj V] with k a b c
  rw [c] at a
  exact ⟨a,b⟩

omit [DecidableEq X] [DecidableEq Y] in
theorem family_compression {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ}
    {A : Matrix X Z ℂ} {B : Matrix Y L ℂ} (c : Compression V W A B) :
    ∀ᶠ k in along, Compression (family k V) (family k W) (entry k A) (entry k B) := by
  filter_upwards [entry_isometry c.first,entry_isometry c.second,family_supported c.active,
    family_embed A B W] with k a b h e
  rw [c.restore] at e
  exact ⟨a,b,h,e.symm⟩

end Holant.Specialization
