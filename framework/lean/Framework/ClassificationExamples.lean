import Framework.PrescribedMonoid
import Framework.LateOrbit
import Framework.Sixteen

/-! All complexity consequences in this module take the finite-domain dichotomy as one explicit argument. Compatibility.Companion supplies the verified theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Applications
open Structure

variable (H : FullDichotomy)
include H

theorem one_label (D : Type) [Fintype D] [DecidableEq D] [Nontrivial D] :
    ∃ F G : Alphabet D, F.count=1 ∧ G.count=1 ∧
      (∀ i, F.arity i=4) ∧ (∀ i, G.arity i=4) ∧
      Signs.Table F={scalarOrbit 0,scalarOrbit 1} ∧ Signs.Table F=Signs.Table G ∧
      ClassifiedAt F (.F0,.Q) (some 4) ∧ ClassifiedAt G (.F0,.Q) (some 4) ∧
      Directed.Passes F ∧ ¬Directed.Passes G ∧ Easy F ∧ Difficult G := by
  obtain ⟨u,k,t⟩ := Signs.hidden D false
  obtain ⟨v,s,p⟩ := Signs.hidden D true
  have a := t.mpr rfl
  have b := Signs.fails D
  exact ⟨_,_,rfl,rfl,fun _ => rfl,fun _ => rfl,k,k.trans s.symm,u,v,a,b,
    (H D _).1 a,((H D _).2 b).1⟩

theorem prescribed {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (A : Paths.Menu D)
    (L : Type) [Fintype L] [DecidableEq L] [Nontrivial L] :
    ∃ F G : Alphabet (D × L),
      Paths.binary F=(Paths.directions A.words).map (Paths.Menu.amp L) ∧
      Paths.binary F=Paths.binary G ∧
      InColumn F .Q ∧ InColumn G .Q ∧ First F (some 4) ∧ First G (some 4) ∧
      Directed.Passes F ∧ ¬Directed.Passes G ∧ Easy F ∧ Difficult G := by
  obtain ⟨u,k,s,_⟩ := A.prescribe L false
  obtain ⟨v,n,p,_⟩ := A.prescribe L true
  exact ⟨_,_,u,u.trans v.symm,k,n,s,p,A.passes,A.fails L,
    (H _ _).1 A.passes,((H _ _).2 (A.fails L)).1⟩

theorem prescribed_arity (D : Type) [Fintype D] [DecidableEq D] (k : 3 ≤ Fintype.card D)
    {n : ℕ} (s : 4≤n) (e : Even n) :
    ∃ F G : Alphabet D, Late.Pair F G n ∧ Late.Closed F ∧ Late.Closed G ∧
      InColumn F .P ∧ Easy F ∧ Easy G := by
  let _ := Fintype.card_pos_iff.mp (show 0<Fintype.card D by omega)
  obtain ⟨F,G,p,t,y⟩ := Late.complete k s e
  exact ⟨_,_,p,t,y,p.old,(H _ F).1 p.passes_left,(H _ G).1 p.passes_right⟩

end Holant.Framework.Applications
