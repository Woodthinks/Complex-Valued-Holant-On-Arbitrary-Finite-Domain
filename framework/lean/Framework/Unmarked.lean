import Framework.Exposure

/-! The unmarked diagram has only pair factors in each example other
than the positive interaction. It is handled by the shared pairing lemma. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure BinaryFactors
variable {B : Type} {c : Kind} {e v : ℕ}

theorem pure_pairs : Factored (fun x : Fin 4 → D =>
    (pairs (Prod.fst ∘ x) : ℂ) * (pairs (Prod.snd ∘ x) : ℂ)) := by
  apply factored_of_pairing
  apply (pairing_four_iff _).mpr
  let a := fun x : Fin 4 → D => if x 0=x 1 then (1:ℂ) else 0
  let b := fun x : Fin 4 → D => if x 2=x 3 then (1:ℂ) else 0
  refine ⟨{0,1},by decide,a,b,?_,?_,?_⟩
  · intro x y k
    unfold a
    rw [k 0 (by decide),k 1 (by decide)]
  · intro x y k
    unfold b
    rw [k 2 (by decide),k 3 (by decide)]
  intro x
  simp only [pairs,Function.comp_apply,a,b,Prod.ext_iff,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  split_ifs <;> simp_all

theorem light_factor (r : Row) (l : c ≠ .hard) (i : Tag) (k : ¬special c i) :
    Factored (data r c i) := by
  have u (t : (Fin 2 → D) → ℂ) : Factored t := short_factor t (by simp)
  rcases i with _|i
  · exact u _
  fin_cases i
  · exact u _
  · exact u _
  · exact pure_pairs
  cases c
  · exact pure_pairs
  · exact (k ⟨rfl,rfl⟩).elim
  · exact (k ⟨rfl,rfl⟩).elim
  · exact (k ⟨rfl,rfl⟩).elim
  · contradiction

theorem broad : 4 ≤ wide c := by cases c <;> decide

theorem unmarked [Fintype B] (r : Row) {G : Graph c v e B}
    (n : eval r G ≠ 0) (s : Fintype.card B < wide c) : marked G=∅ := by
  by_contra a
  have b := Nat.le_mul_of_pos_left (wide c) (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr a))
  exact s.not_ge (b.trans (bound G (right_nonzero r G n)))

theorem single_mark [Fintype B] (r : Row) {G : Graph c v e B}
    (n : eval r G ≠ 0) (s : Fintype.card B ≤ wide c) : (marked G).card ≤ 1 := by
  have p := (bound G (right_nonzero r G n)).trans s
  exact Nat.le_of_mul_le_mul_right (by rw [one_mul];exact p) (show 0<wide c from
    lt_of_lt_of_le (by decide : 0<4) broad)

theorem no_mark {G : Graph c v e B} (h : marked G=∅) (a : Fin v) :
    ¬special c (G.label a) := fun t =>
  (Finset.notMem_empty a) (h ▸ (show a ∈ marked G from Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩))

theorem small [Fintype B] (r : Row) {G : Graph c v e B} (l : c ≠ .hard)
    (m : marked G=∅) : Factored (eval r G) := by
  have k := factored_product (fun a => data r c (G.label a))
    (fun a => light_factor r l _ (no_mark m a))
  exact factored_trace (k.rename G.pin)

theorem plain (r : Row) : InColumn (lang r .plain) .P := by
  apply factored_column
  exact fun i => light_factor r (by decide : Kind.plain ≠ .hard) (some i)
    (fun h => Bool.false_ne_true h.1)

end Holant.Framework.Examples
