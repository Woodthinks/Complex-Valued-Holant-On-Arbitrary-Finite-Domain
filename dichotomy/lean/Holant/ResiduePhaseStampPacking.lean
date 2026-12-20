import Holant.ResidueTerminalPairStamp

/-! A pair of ports, its native slice and its cut determine a single
row record. The pivot refers to the very matrix placed in that record. -/
set_option autoImplicit false
namespace Holant.Oracle.Modular.TerminalProjectors.VisitBranch

theorem PairCoordinates.from_cut
    (P1 : Type)
    (P2 : ∀ (_ : P1), Prop)
    (P3 : Type)
    (P4 : Type)
    (P5 : ∀ (_ : P3) (_ : P4), Prop)
    (P6 : ∀ (_ : P1) (_ : P3), Type)
    (P7 : ∀ (_ : P1) (_ : P4), Type)
    (P8 : ∀ (_ : P1) (_ : P3) (_ : P4), Type)
    (P9 : ∀ (_ : P3), Prop)
    (P10 : ∀ (_ : P4), Prop)
    (P11 : ∀ (_ : P3), Prop)
    (P12 : ∀ (_ : P4), Prop)
    (P13 : ∀ (row : P1) (_ : P2 row) (physicalI : P3) (_ : P6 row physicalI) (_ : P9 physicalI), Prop)
    (P14 : ∀ (row : P1) (_ : P2 row) (physicalJ : P4) (_ : P7 row physicalJ) (_ : P10 physicalJ), Prop)
    (P15 : Type)
    (P16 : Type)
    (P17 : ∀ (row : P1) (physicalI : P3) (physicalJ : P4) (_ : P5 physicalI physicalJ) (_ : P6 row physicalI) (_ : P7 row physicalJ) (_ : P8 row physicalI physicalJ) (_ : P15), Prop)
    {Base : Type} (left right : P15 → P16 → Prop) (pivot : P15 → Base → Prop)
    (cut : ∀ r, P2 r → P15 → Prop)
    (point : ∃ r, P2 r)
    (atRow : ∀ r (a : P2 r),
      ∃ (i : P3) (j : P4) (diff : P5 i j) (e : P6 r i) (f : P7 r j)
        (w : P8 r i j) (B : P15) (C : P16) (b : Base),
        P9 i ∧ P10 j ∧ P17 r i j diff e f w B ∧ left B C ∧ right B C ∧
        pivot B b ∧ cut r a B ∧ ∃ (ei : P9 i) (ej : P10 j),
        P11 i ∧ P12 j ∧ P13 r a i e ei ∧ P14 r a j f ej) :
    ∃ (s : PairCoordinates P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17
      (fun B C => left B C ∧ right B C)) (b : Base),
      pivot s.pair b ∧ cut s.row s.labels s.pair := by
  obtain ⟨r,a⟩ := point
  obtain ⟨i,j,diff,e,f,w,B,C,b,_,_,origin,l,u,piv,h,ei,ej,start,finish,src,tgt⟩ := atRow r a
  exact ⟨⟨r,a,i,j,diff,e,f,w,ei,ej,start,finish,src,tgt,B,C,origin,⟨l,u⟩⟩,b,piv,h⟩

end Holant.Oracle.Modular.TerminalProjectors.VisitBranch
