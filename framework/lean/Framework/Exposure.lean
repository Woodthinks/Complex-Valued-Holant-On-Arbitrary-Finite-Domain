import Framework.Hyperbolic

/-! The isotropic index counts the higher-arity inputs of a contributing
wiring. At equality, all exposed second coordinates are on the same line. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Examples
open Structure Charge BinaryCode Letters
variable {B : Type} {c : Kind} {e v : ℕ}

def special (c : Kind) (i : Tag) := high c = true ∧ i=some 3
instance (c : Kind) (i : Tag) : Decidable (special c i) := by unfold special;infer_instance

def marked (G : Graph c v e B) := Finset.univ.filter (fun i => special c (G.label i))

theorem tag_grade (h : high c = true) (i : Tag)
    (x : Fin (ar c i) → Bool) (k : plane.read x (Y c i) ≠ 0) :
    grade x = if special c i then (wide c : ℤ) else 0 := by
  rcases i with _|i
  · rw [ite_eq_right (by simp [special])]
    exact wire_grade _ k
  fin_cases i
  · rw [ite_eq_right (fun a => (by decide : (0:Fin 4) ≠ 3) (Option.some.inj a.2))]
    exact wire_grade _ k
  · rw [ite_eq_right (fun a => (by decide : (1:Fin 4) ≠ 3) (Option.some.inj a.2))]
    exact wire_grade _ k
  · rw [ite_eq_right (fun a => (by decide : (2:Fin 4) ≠ 3) (Option.some.inj a.2))]
    exact pair_grade _ k
  · rw [ite_eq_left (by exact ⟨h,rfl⟩)]
    cases c
    · contradiction
    · exact strand_grade _ k
    · exact strand_grade _ k
    · exact strand_grade _ k
    · contradiction

variable [Fintype B] (G : Graph c v e B)

theorem load (h : high c=true) (t : Choice G (I := Bool))
    (k : plane.gates G (Y c) t * plane.gains G t ≠ 0) :
    grade (outer G t) = (marked G).card * (wide c : ℤ) := by
  rw [grade,← flow _ _ (right_ne_zero_of_mul k),Prod.fst_sum,Finset.sum_apply]
  change (∑ a, grade (t a))=_
  have b := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul k)
  rw [Finset.sum_congr rfl (fun i m => tag_grade h _ _ (b i m)),← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]
  rfl

theorem top (x : B → Bool) : grade x ≤ (Fintype.card B : ℤ) ∧
    (grade x=(Fintype.card B : ℤ) → x=fun _ => false) := by
  have m : number x false ≤ Fintype.card B :=
    (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  rw [grade,signed _ plane.inv]
  refine ⟨by omega,fun t => ?_⟩
  have q : (Finset.univ.filter (fun i => x i=false)).card=(Finset.univ : Finset B).card := by
    rw [Finset.card_univ]
    change number x false=_
    omega
  exact funext fun i => Finset.card_filter_eq_iff.mp q i (Finset.mem_univ i)

omit [Fintype B] in
theorem high_mark (w : (marked G).Nonempty) : high c=true := by
  obtain ⟨_,m⟩ := w
  exact (Finset.mem_filter.mp m).2.1

theorem bound (n : G.eval (Y c) ≠ 0) :
    (marked G).card * wide c ≤ Fintype.card B := by
  by_cases a : (marked G).Nonempty
  · obtain ⟨x,b⟩ := Function.ne_iff.mp n
    rw [plane.summands,Finset.sum_apply] at b
    change _ ≠ (0:ℂ) at b
    obtain ⟨t,_,m⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
    rw [Pi.smul_apply,smul_eq_mul] at m
    have k := (top (outer G t)).1
    rw [load G (high_mark G a) _ (left_ne_zero_of_mul m)] at k
    exact_mod_cast k
  rw [Finset.not_nonempty_iff_eq_empty.mp a,Finset.card_empty,zero_mul]
  exact Nat.zero_le _

theorem exposed (w : (marked G).Nonempty) (h : wide c=Fintype.card B) :
    ∃ z : ℂ, G.eval (Y c)=z • plane.word (fun _ => false) := by
  let r t := plane.gates G (Y c) t * plane.gains G t
  refine ⟨∑ t, r t,?_⟩
  rw [plane.summands,Finset.sum_smul]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases m : r t=0
  · change r t • _ = _
    rw [m,zero_smul,zero_smul]
  have u : Fintype.card B ≤ (marked G).card*wide c :=
    h.symm.le.trans (Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr w))
  have k := load G (high_mark G w) t m
  have e := (top (outer G t)).2 (le_antisymm (top _).1 (by rw [k]; exact_mod_cast u))
  rw [e]

end Holant.Framework.Examples
