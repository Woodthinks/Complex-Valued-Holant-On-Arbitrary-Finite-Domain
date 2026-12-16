import Holant.PlacementStrict
import Holant.IsolatedGram
import Holant.CookSelect
import Holant.CookCompressed
import Holant.SpecializationSynchronized
import Holant.RankFamily

/-!
# The two terminal cases of a compressed register

A single supplied pair contains either a strict classical interaction
or a synchronized direct sum. In the second case a distinguishing family
isolates one sector and the same Gram reduction applies there.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed.Placement
open Holant.Interpolation Rank Oracle Channel Channel.Register Matrix
open scoped Kronecker
variable {C D X Y Z I : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable {code answer : Z → Word} {R : Submonoid (Op (X × X))}
variable (P : Placement C D Y)
variable (E : Matrix Y X ℂ) (L : Matrix X Y ℂ)
variable (T : Submonoid (Op (Y × Y)))

def represented (ok : Answer → Prop) :=
  Transport T (fun _ : Unit => TwoWire.embed E L)
    (Offers true ok (P.pair P).coordinates.symm)

theorem received {Q U : Op (X × X)}
    (s : Source (P.represented E L T (Matches code answer)) R)
    (h : Admitted R Q U) (a : Alg Q) (b : Alg U) :
    ∃ V : Set (Gate P.ports.double D), FiniteSupply true (Matches code answer) V ∧
      ∀ M ∈ insert U (insert Q (Carr R)),
        Directed.expand P.ports P.coordinates (TwoWire.embed E L M) ∈ V := by
  obtain ⟨W,_,t,m⟩ := s.simultaneously h a b
  exact ⟨_,P.double_supply t.eval,fun M hm => ⟨_,m () M hm,rfl⟩⟩

variable [Fintype I] {F : I → Op X}

theorem represented_strict (e : L * E = 1)
    (legal : ∃ a, Matches code answer a)
    (s : Source (P.represented E L T (Matches code answer)) R)
    (r : Resolution F) (g : BlockGraph R F) : Hard code answer := by
  obtain ⟨Q,W,U,hQ,w,j,a,b⟩ := Specialization.strict_endpoint s.field r g
  obtain ⟨V,v,p⟩ := P.received E L T s j a b
  refine compressed_hard P.ports P.coordinates E L e legal hQ w v ?_ (p _ (Or.inl rfl))
  have z := p _ (Or.inr (Or.inr R.one_mem))
  rwa [TwoWire.embed,Matrix.mul_one,← Matrix.mul_kronecker_mul] at z

theorem represented_sync (e : L * E = 1)
    (legal : ∃ a, Matches code answer a)
    (s : Source (P.represented E L T (Matches code answer)) R)
    (g : Obstruction R F) : Hard code answer := by
  obtain ⟨J,hf,hd,Q,A,W,U,hQ,h,a,b,hw,i,hg⟩ := Specialization.synchronized_endpoint s.field g
  obtain ⟨V,v,p⟩ := P.received E L T s h a b
  let : ∀ i, Nonempty (J i) := hQ.nonempty
  have t := v.synchronize P.coordinates (fun j => E*A j) (fun j => (A j)ᴴ*L)
    (hQ.ambient_iso E L e) (hQ.ambient_orth E L e) W hw (by
      intro k
      rw [← hQ.ambient E L]
      apply p
      cases k
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl) i
  exact TwoWire.isolated_gram legal (hw i) hg t.finite

theorem register_hard (e : L * E = 1)
    (legal : ∃ a, Matches code answer a)
    (s : Source (P.represented E L T (Matches code answer)) R)
    (r : Resolution F) (g : BlockGraph R F ∨ Obstruction R F) : Hard code answer :=
  g.elim (P.represented_strict E L T e legal s r) (P.represented_sync E L T e legal s)

end Holant.Cook.Directed.Placement
