import Holant.Encoding
import Holant.Covers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Length of the explicit incidence encoding

Each edge identifier occurs once on each side. Summing the lengths of
all slot records through the port bijection therefore gives an exact
quadratic formula, valid for loops, parallel edges and empty instances.
-/

set_option autoImplicit false

namespace Holant.Encoding
open Oracle

variable {D : Type} {F : Alphabet D}

theorem vector_length {n : ℕ} (f : Fin n → Word) :
    (vector f).length = ∑ i, (2 * (f i).length + 1) := by
  unfold vector
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [List.ofFn_succ,pack,push_length,Fin.sum_univ_succ,ih]

theorem header_length_eq {k m : ℕ} (f : Fin m → Option (Fin k)) (w : Word) :
    (header (List.ofFn f) w).length =
      (∑ v, 2 * (label (f v)).length) + 2*m + 1 + w.length := by
  induction m with
  | zero => simp [header,Nat.add_comm]
  | succ m ih =>
    rw [List.ofFn_succ,header,List.length_cons,push_length,Fin.sum_univ_succ,ih]
    omega

theorem slot_mass (n : ℕ) :
    (∑ i : Fin n, ∑ b : Bool, (2 * (slot (.inl (i,b))).length + 1)) =
      2*n^2 + 4*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fintype.sum_bool,slot,List.length_cons,unary,List.length_replicate,
      Fin.val_castSucc,Fin.val_last] at ih ⊢
    rw [ih]
    ring

/-- The incidence block depends on the graph only through m and n. -/
theorem rows_length (F : Alphabet D) {m n : ℕ}
    (G : Wiring F.degree (Fin m) (Fin n) Empty) :
    (rows F G).length = 4*n^2 + 8*n + m := by
  let cost := fun p : (Fin n × Bool) ⊕ Empty => 2 * (slot p).length + 1
  have h : (∑ v, ∑ j : Fin (F.degree (G.label v)), cost (G.pin ⟨v,j⟩)) =
      2*n^2 + 4*n := by
    have he := G.pin.sum_comp cost
    rw [Fintype.sum_sigma,Fintype.sum_sum_type,Fintype.sum_prod_type] at he
    simpa only [Fintype.sum_empty, Nat.add_zero] using
      he.trans (by simpa only [Fintype.sum_empty, Nat.add_zero] using slot_mass n :
        _ = 2*n^2 + 4*n)
  unfold rows
  simp only [vector_length,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one]
  simp only [cost, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one] at h
  rw [h]
  ring

/-- Exact bit cost, with a separate contribution for variable label lengths. -/
theorem input_length (G : Instance F) :
    (input G).length = 4 * G.edges^2 + 10*G.edges + 5*G.vertices + 3 +
      ∑ v, 2 * (label (G.graph.label v)).length := by
  rw [input,header_length_eq,push_length,push_length,rows_length]
  simp only [unary,List.length_replicate]
  ring

theorem label_length {k : ℕ} (a : Option (Fin k)) : (label a).length ≤ k := by
  cases a with
  | none => exact Nat.zero_le _
  | some i =>
    simp only [label,unary,List.length_cons,List.length_replicate]
    exact i.isLt

theorem input_le (G : Instance F) :
    (input G).length ≤ (2 * F.count + 5) * (G.size + 1)^2 := by
  have h₁ : (∑ v, 2 * (label (G.graph.label v)).length) ≤
      2 * F.count * (G.size+1)^2 := by
    have hm : G.vertices ≤ (G.size+1)^2 := by
      rw [pow_two]
      exact (show G.vertices ≤ G.size+1 from by unfold Diagram.size; omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    calc
      _ ≤ ∑ _ : Fin G.vertices, 2 * F.count :=
        Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (label_length _))
      _ = 2 * F.count * G.vertices := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ hm
  have h₂ : 4 * G.edges^2 + 10*G.edges + 5*G.vertices + 3 ≤ 5 * (G.size+1)^2 := by
    unfold Diagram.size
    let v := G.vertices
    let e := G.edges
    have slack : 4*e^2 + 10*e + 5*v + 3 + (5*v^2+10*v*e+5*v+e^2+2) =
        5 * (v+e+1)^2 := by ring
    exact (Nat.le_add_right _ _).trans slack.le
  rw [input_length, Nat.add_mul]
  exact (Nat.add_le_add h₂ h₁).trans (Nat.add_comm _ _).le

/-- A two-sided comparison between the cover order and its oracle query. -/
theorem input_expand_le (G : Gadget F) (c : Cover) :
    (input (G.expand c)).length ≤ (2*F.count + 5) * (c.n * (G.size+2) + 1)^2 := by
  simpa only [Diagram.size_expand] using input_le (G.expand c)

theorem input_expand_ge (G : Gadget F) (c : Cover) :
    c.n * (G.size+2) ≤ (input (G.expand c)).length := by
  simpa only [Diagram.size_expand] using size_le (G.expand c)

theorem input_expand_quadratic (G : Gadget F) (c : Cover) :
    (input (G.expand c)).length ≤ (2*F.count+5) * (G.size+2)^2 * (c.n+1)^2 := by
  refine (input_expand_le G c).trans ?_
  rw [Nat.mul_assoc (2*F.count+5), ← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [Nat.mul_add (G.size+2) c.n 1, Nat.mul_one, Nat.mul_comm (G.size+2) c.n]
  omega

/-- A fixed gadget provides an explicit polynomial in the cover order. -/
def coverBound (G : Gadget F) : Bound := ⟨(2*F.count+5) * (G.size+2)^2, 2⟩

theorem cover_query_size (G : Gadget F) (c : Cover) :
    (input (G.expand c)).length ≤ (coverBound G).eval c.n :=
  input_expand_quadratic G c

/-- In this unary incidence encoding the quadratic dependence on cover
order is sharp. Each sheet adds two edges even for a loop-free gadget. -/
theorem input_expand_lower (G : Gadget F) (c : Cover) :
    16*c.n^2 + 3 ≤ (input (G.expand c)).length := by
  have h : (G.expand c).edges = c.n * (G.edges + 2) := by
    rfl
  have hm : 2 * c.n ≤ (G.expand c).edges := by
    rw [h,Nat.mul_comm 2 c.n]
    exact Nat.mul_le_mul_left c.n (Nat.le_add_left _ _)
  have hq : 16*c.n^2 ≤ 4*(G.expand c).edges^2 := by
    rw [show 16*c.n^2 = 4*(2*c.n)^2 from by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
  rw [input_length]
  omega

/-- Routing permutations do not affect the length of an oracle query. -/
theorem cover_length_eq (G : Gadget F) (c d : Cover) (h : c.n = d.n) :
    (input (G.expand c)).length = (input (G.expand d)).length := by
  rcases c with ⟨n,π,η⟩
  rcases d with ⟨m,ρ,τ⟩
  change n = m at h
  subst m
  rw [input_length,input_length]
  rfl


end Holant.Encoding
