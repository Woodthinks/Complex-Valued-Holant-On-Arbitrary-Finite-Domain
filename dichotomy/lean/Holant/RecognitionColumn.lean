import Holant.RecognitionCuts
import Holant.BinaryPairing

/-! A fixed-format algorithm for the four structural columns. Column P
is tested on the original labels even when some arities are odd.
The two four-port tests distinguish Q, T and H outside P. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.BinaryFactors
open Structure

variable {D : Type} {n : ℕ}

theorem factored_iff_square {f : Tensor D n} :
    Factored f ↔ Pairing (square f) := by
  refine ⟨fun h => ?_,factored_of_square⟩
  have p := factored_product (fun _ : Bool => f) (fun _ => h)
  exact (p.rename (squareOrder n)).pairing ⟨n,rfl⟩

variable [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D)

theorem P_iff : InColumn F .P ↔ ∀ i, Factored (F.entry i) :=
  ⟨labels_of_P F,factored_column⟩

theorem outside_P_bound (hp : ¬InColumn F .P) :
    ∃ i b, LeastWitness F b ∧ b ≤ evenSize (F.arity i) := by
  obtain ⟨i,bad⟩ := not_forall.mp (mt (P_iff F).mpr hp)
  exact ⟨i,witness_from_label F i bad⟩

end Holant.BinaryFactors

namespace Holant.Oracle.Recognition
open Structure MvPolynomial BinaryFactors
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D)

theorem locus_P : Locus Input.val (fun a : Input F => InColumn a.language .P) := by
  let t := fun i : Fin F.count => fun a : Input F => a.language.entry i
  have poly (i : Fin F.count) : PolynomialTensor Input.val (t i) := by
    refine ⟨fun u => X ⟨i,u⟩,fun u a => ?_⟩
    exact eval₂_X _ _ _
  let R := fun a : Input F => fun i => Pairing (square (t i a))
  have e (i : Fin F.count) : Locus Input.val (fun a => R a i) :=
    (poly i).square.pairing ⟨_,rfl⟩
  apply (Locus.all (R := R) e).congr
  intro a
  rw [P_iff]
  exact forall_congr' fun i => factored_iff_square.symm

def column (a : Input F) : Column :=
  if InColumn a.language .P then .P else
    if HasQ a.language then .Q else if Structure.Witness a.language 4 then .T else .H

theorem in_column (a : Input F) : InColumn a.language (column F a) := by
  unfold column
  split
  · assumption
  rename_i np
  split
  · assumption
  rename_i nq
  split
  · exact ⟨‹_›,nq⟩
  · exact (high_iff _).mpr ⟨by
      obtain ⟨_,b,h,_⟩ := outside_P_bound a.language np
      exact ⟨b,h.1⟩,‹_›⟩

theorem column_test : Tests Input.word (column F) := by
  have p := (locus_P F).test
  have q := (locus_off_Q F).test
  have w := (locus_no_four F).test
  have c := p.map₂ (q.map₂ w Prod.mk) Prod.mk
  refine c.determines ?_
  intro a b eq
  have e := Prod.mk.inj eq
  have d := Prod.mk.inj e.2
  have p' : InColumn a.language .P ↔ InColumn b.language .P := Iff.of_eq e.1
  have q' : HasQ a.language ↔ HasQ b.language := not_iff_not.mp (Iff.of_eq d.1)
  have w' : Structure.Witness a.language 4 ↔ Structure.Witness b.language 4 :=
    not_iff_not.mp (Iff.of_eq d.2)
  simp only [column,p',q',w']

def columnCode : Column → Word
  | .P => [false,false]
  | .H => [false,true]
  | .Q => [true,false]
  | .T => [true,true]

theorem columnCode_injective : Function.Injective columnCode := by
  rintro (_|_|_|_) (_|_|_|_) <;> simp [columnCode]

theorem column_inFP : InFP Input.word (fun a : Input F => columnCode (column F a)) :=
  ((column_test F).output columnCode).inFP trivial

end Holant.Oracle.Recognition
