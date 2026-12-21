import Framework.Unmarked

/-! In the copy and six-port examples two constant assignments witness
every nontrivial flattening. In the triple example only three sites
change, and they meet both blocks of every pairing. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure BinaryFactors

def extra (c : Kind) (x : Fin (wide c) → D) : ℂ :=
  (upper c (Prod.fst ∘ x) : ℂ) * branch c (Prod.snd ∘ x)

def input (r : Row) (c : Kind) : Diagram (lang r c) (Fin (wide c)) :=
  singleDiagram (lang r c) (3:Fin 4) (Equiv.refl _)

theorem input_eval (r : Row) (c : Kind) : (input r c).eval=extra c := by
  funext x
  exact singleDiagram_eval (lang r c) (3:Fin 4) (Equiv.refl _) x

def copy {n : ℕ} (x : Fin n → D) : ℂ :=
  (allEq (Prod.fst ∘ x):ℂ) * strand (Prod.snd ∘ x)

theorem copy_connected {n : ℕ} : Indecomposable (copy (n := n)) := by
  let a := fun _ : Fin n => ((0,0):D)
  let b := fun _ : Fin n => ((1,0):D)
  have u : copy a=1 := by simp [a,copy,allEq,strand,U]
  have v : copy b=1 := by simp [b,copy,allEq,strand,U]
  refine ⟨fun z => one_ne_zero (u.symm.trans (congrFun z a)),fun s l r k => ?_⟩
  obtain ⟨i,p⟩ := Finset.card_pos.mp l
  obtain ⟨j,_,q⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show s.card < (Finset.univ : Finset (Fin n)).card by simpa using r)
  have z : copy (mix s a b)=0 := by
    have t : ¬∀ m k, (mix s a b m).1=(mix s a b k).1 :=
      fun e => by have w := e i j;simp [mix,a,b,p,q] at w
    simp [copy,allEq,t]
  have h := (splits_iff_minors _ _).mp k a b
  simp [u,v,z] at h

theorem copy_Q (r : Row) : HasQ (lang r .copy) := by
  refine ⟨input r .copy,?_⟩
  erw [input_eval]
  exact copy_connected

theorem six_H (r : Row) : First (lang r .six) (some 6) := by
  have i : Indecomposable ((input r .six).eval) := by rw [input_eval];exact copy_connected
  refine ⟨⟨by decide,⟨3,rfl⟩,input r .six,i.1,
    fun h => (factored_of_pairing h).not_indecomposable (by decide) i⟩,?_⟩
  rintro k ⟨_,even,G,n,b⟩
  by_contra! t
  rw [original G] at n b
  apply b
  exact (small r (by decide) (unmarked r n (by rw [Fintype.card_fin];exact t))).pairing even

def a3 (z : K) : Fin 4 → D := ![(0,0),(z,0),(z,0),(z,0)]

theorem a3_val (z : K) : extra .triple (a3 z)=1 := by
  change (triple (Prod.fst ∘ a3 z):ℂ) * strand (Prod.snd ∘ a3 z)=1
  simp [triple,a3,strand,U,Fin.prod_univ_four]

theorem a3_cuts (s : Finset (Fin 4)) (m : s.card=2) :
    ∃ i j : Fin 4, i ≠ 0 ∧ j ≠ 0 ∧ i ∈ s ∧ j ∉ s := by
  revert s
  decide

theorem triple_not_paired : ¬ Pairing (extra .triple) := by
  intro h
  obtain ⟨s,m,p⟩ := (pairing_four_iff _).mp h
  obtain ⟨i,j,k,l,a,b⟩ := a3_cuts s m
  let x := Prod.fst ∘ mix s (a3 0) (a3 1)
  have u : x i=0 := by simp [x,mix,a,a3];fin_cases i <;> rfl
  have v : x j=1 := by simp [x,mix,b,a3];fin_cases j <;> simp_all
  have z : triple x=0 := by
    unfold triple
    split
    next w =>
      have e (d : Fin 4) (g : d ≠ 0) : x d=x 3 := by
        fin_cases d
        · contradiction
        · exact w.2.1.trans w.2.2
        · exact w.2.2
        · rfl
      exact (zero_ne_one (u.symm.trans ((e i k).trans ((e j l).symm.trans v)))).elim
    rfl
  have t : extra .triple (mix s (a3 0) (a3 1))=0 := by
    change (triple x:ℂ)*_=0
    rw [z,Nat.cast_zero,zero_mul]
  have e := (splits_iff_minors _ _).mp p (a3 0) (a3 1)
  erw [t,zero_mul,a3_val,one_mul] at e
  exact one_ne_zero e

theorem triple_witness (r : Row) : Witness (lang r .triple) 4 := by
  refine ⟨by decide,⟨2,rfl⟩,input r .triple,?_⟩
  erw [input_eval]
  exact ⟨fun z => one_ne_zero ((a3_val 0).symm.trans (congrFun z _)),triple_not_paired⟩

end Holant.Framework.Examples
