import Framework.Decoding

/-! Arithmetic realification of a component, including coefficient
growth and membership of the original value in the indicated field. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Realification

theorem growth (l n : ℕ) :
    (coeffs l n).1.natAbs ≤ (l+2)^n ∧ (coeffs l n).2.natAbs ≤ (l+2)^n := by
  induction n with
  | zero => simp [coeffs]
  | succ n ih =>
    rw [coeffs,pow_succ',Nat.add_mul]
    constructor
    · apply (Int.natAbs_sub_le _ _).trans
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      have z := Nat.mul_le_mul_left l ih.2
      omega
    · apply (Int.natAbs_add_le _ _).trans
      omega

variable {K : Subfield ℝ}

theorem Over.add {z w : ℂ} (h : Over K z) (k : Over K w) : Over K (z+w) :=
  ⟨K.add_mem h.1 k.1,K.add_mem h.2 k.2⟩

theorem Over.mul {z w : ℂ} (h : Over K z) (k : Over K w) : Over K (z*w) :=
  ⟨K.sub_mem (K.mul_mem h.1 k.1) (K.mul_mem h.2 k.2),
   K.add_mem (K.mul_mem h.1 k.2) (K.mul_mem h.2 k.1)⟩

variable {I V E D : Type} {r : I → ℕ} (G : Wiring r V E Empty)
  (f : (i : I) → (Fin (r i) → D) → ℂ)
  [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]

theorem eval_over (hf : ∀ i x, Over K (f i x)) : Over K (G.eval f Empty.elim) := by
  refine Finset.sum_induction _ _ (fun _ _ => Over.add) ⟨K.zero_mem,K.zero_mem⟩ ?_
  intro x _
  exact Finset.prod_induction _ _ (fun _ _ => Over.mul) ⟨K.one_mem,K.zero_mem⟩
    (fun _ _ => hf _ _)

variable [DecidableEq V] [DecidableEq D] [Nonempty V]

theorem one_query (c : Connected G) (hf : ∀ i x, Over K (f i x))
    {β : ℝ} {l : ℕ} (h : 3 < l) (hb : β^2 = (l : ℝ)) (hout : β ∉ K)
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K)
    (he : ((x + β*y : ℝ) : ℂ) = answer G (tag f (alpha β)) (fun _ => .signed)) :
    recover l (Fintype.card V) x y = G.eval f Empty.elim := by
  rw [fixed_tag G f c,Complex.ofReal_inj] at he
  have hz := eval_over G f hf
  exact readTag_inverse K h hb hout Fintype.card_pos hz.1 hz.2 hx hy he

/-- Both coefficients are computed by the fixed recurrence. Their growth
is bounded by a fixed base to the number of vertices. -/
theorem component_code (c : Connected G) (hf : ∀ i x, Over K (f i x))
    {β : ℝ} {l : ℕ} (h : 3 < l) (hb : β^2 = (l : ℝ)) (hout : β ∉ K) :
    ∃! p : K × K, ((p.1.val + β*p.2.val : ℝ) : ℂ) =
      answer G (tag f (alpha β)) (fun _ => .signed) ∧
      recover l (Fintype.card V) p.1.val p.2.val = G.eval f Empty.elim := by
  have hz := eval_over G f hf
  have two : (2:ℝ) ∈ K := by simpa only [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
  let n := Fintype.card V
  let x : K := ⟨_,K.mul_mem (K.mul_mem two (K.intCast_mem (coeffs l n).1)) hz.1⟩
  let y : K := ⟨_,K.mul_mem (K.mul_mem (K.neg_mem two) (K.intCast_mem (coeffs l n).2)) hz.2⟩
  have e : ((x.val + β*y.val : ℝ) : ℂ) = answer G (tag f (alpha β)) (fun _ => .signed) := by
    rw [fixed_tag G f c,Complex.ofReal_inj]
    exact (readTag_eq hb n _).symm
  refine ⟨(x,y),⟨e,one_query G f c hf h hb hout x.property y.property e⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hu,_⟩
  obtain ⟨eq1,eq2⟩ := coordinates_unique K hout u.property v.property x.property y.property
    (Complex.ofReal_injective (hu.trans e.symm))
  exact Prod.ext (Subtype.ext eq1) (Subtype.ext eq2)

end Holant.Framework.Realification
