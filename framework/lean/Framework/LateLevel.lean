import Framework.LateMenu
import Framework.Partition

/-! Equality of the lower tables, including the original scalar of each nonzero output. One high label forces the first failure at the prescribed level. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Late.Axis
open Letters Slots Structure BinaryFactors
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D]
variable {S : Letters D I} (a : Axis S)

def Outputs (F : Alphabet D) (B : Type) : Set ((B → D) → ℂ) :=
  insert 0 (Set.range (fun T : Diagram F B => T.eval))

variable (ok : Integral S) (n : ℕ)

theorem below (B : Type) [Fintype B] (b : Fintype.card B<n) :
    Outputs (a.lang ok n true) B=Outputs (a.lang ok n false) B := by
  ext y
  constructor
  · rintro (k|⟨T,rfl⟩)
    · exact Or.inl k
    by_cases q : T.eval=0
    · exact Or.inl q
    exact Or.inr (identical (G := T.graph) (a.allows ok n) b q)
  rintro (k|⟨T,rfl⟩)
  · exact Or.inl k
  exact Or.inr (Slots.rewrite T.graph _ _ (a.recover ok n))

def Anchors : Prop :=
  ∃ d e, S.U d a.u=1 ∧ S.U d a.v=0 ∧ S.U e a.u=0 ∧ S.U e a.v=1

omit [DecidableEq D] [DecidableEq I] in
theorem connected (p : a.Anchors) (k : 0<n) : Indecomposable (a.high (Fin n)) := by
  obtain ⟨d,e,u,v,g,h⟩ := p
  let x := fun _ : Fin n => d
  let y := fun _ : Fin n => e
  have s : a.high (Fin n) x=1 := by simp [high,base,word,k.ne',x,u,v]
  have t : a.high (Fin n) y=1 := by simp [high,base,word,k.ne',y,g,h]
  refine ⟨fun z => one_ne_zero (s.symm.trans (congrFun z x)),fun A l r m => ?_⟩
  obtain ⟨i,o⟩ := Finset.card_pos.mp l
  obtain ⟨j,_,w⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show A.card < (Finset.univ : Finset (Fin n)).card by simpa using r)
  have z : a.high (Fin n) (mix A x y)=0 := by
    unfold high base
    rw [Pi.add_apply,word,word,Finset.prod_eq_zero (Finset.mem_univ j) ?_,
        Finset.prod_eq_zero (Finset.mem_univ i) ?_,zero_add]
    · simp [mix,o,x,v]
    · simp [mix,w,y,g]
  have b := (splits_iff_minors _ _).mp m x y
  simp [z,s,t] at b

variable [Nonempty D]

omit [DecidableEq I] in
theorem background : InColumn (a.lang ok n false) .P := factored_column (a.factors ok n)

omit [Nonempty D] [DecidableEq I] in
theorem input : ∃ T : Diagram (a.lang ok n true) (Fin n), T.eval=a.high (Fin n) :=
  (a.menu ok n true).realize (.inr none)

theorem level (p : a.Anchors) (k : 4 ≤ n) (e : Even n) :
    First (a.lang ok n true) (some n) := by
  obtain ⟨T,b⟩ := a.input ok n
  have j := a.connected n p (by omega)
  refine ⟨⟨k,e,T,by rw [b];exact j.1,?_⟩,?_⟩
  · rw [b];intro t
    exact (factored_of_pairing t).not_indecomposable (by omega) j
  rintro m ⟨d,h,H,z,l⟩
  by_contra! r
  obtain ⟨U,c⟩ := identical (G := H.graph) (a.allows ok n) (by simpa using r) z
  exact a.background ok n m ⟨d,h,U,by rw [c];exact z,by rw [c];exact l⟩

end Holant.Framework.Late.Axis
