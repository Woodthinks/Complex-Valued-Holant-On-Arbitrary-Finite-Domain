import Holant.ChannelFlagRestrict
import Holant.ChannelFlagLabels

/-!
# Recovering a position filtration from its trace projection

A coordinate slice first gives a one-sided degree estimate. Applying
the projection to the transposed ambient matrix unit and pairing by
trace supplies the opposite estimate. This avoids choosing lifts of
projective cocharacters in positive characteristic.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled

open Matrix Finset Link
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {u : X → ℝ} {v : Y → ℝ} {w : Z → ℝ}

structure Factor (K X Y : Type) [Field K] [Fintype X] [Fintype Y] [DecidableEq X] where
  place : Y ↪ X
  embed : Matrix Y Y K → Matrix X X K
  read : Matrix X X K → Matrix Y Y K
  acts : ∀ N, embed N * inc K place = inc K place * N
  paired : ∀ N M, trace (embed N * M) = trace (N * read M)

theorem unconj (g : (Matrix X X K)ˣ) (M : Matrix X X K) :
    conj g (conj g⁻¹ M) = M := by
  rw [← conj_var,mul_inv_cancel]
  simp [conj]

theorem conj_trace (g : (Matrix X X K)ˣ) (M N : Matrix X X K) :
    trace (conj g M * N) = trace (M * conj g⁻¹ N) := by
  rw [conj,conj]
  change trace (g.val * M * g.inv * N) = trace (M * (g.inv * N * g.val))
  rw [mul_assoc,mul_assoc,Matrix.trace_mul_comm]
  simp only [mul_assoc]

variable {g : (Matrix X X K)ˣ} {q : (Matrix Y Y K)ˣ} (A : Factor K X Y)

def Factor.Admissible (u : X → ℝ) (g : (Matrix X X K)ˣ) :=
  ∀ M r, Bound u u r (conj g M) → Bound u u r (conj g (A.embed (A.read M)))

def Factor.Indexed {T : Type} [DecidableEq T] (u : X → ℝ) (g : (Matrix X X K)ˣ)
    (p : Y → T) :=
  ∀ t, Down u u (conj g (A.embed (projector K p t)))

theorem Factor.frame {T : Type} [DecidableEq T] [Fintype T] (p : Y → T)
    (hp : A.Indexed u g p) :
    ∃ v q, InBlocks p q ∧ Restricts u g A.place v q := by
  obtain ⟨s,B,hB⟩ := restrict u g A.place
  have he : Separated p s B := by
    intro t
    exact bound_zero.mp (hB _ _ (A.acts _) 0 (bound_zero.mpr (hp t)))
  obtain ⟨v,q,hq,ht⟩ := separate p he
  refine ⟨v,q,hq,fun M N hn r h => ?_⟩
  apply conj_pull ht
  rw [← conj_var,inv_mul_cancel_right]
  exact hB M N hn r h

theorem Factor.unit_bound (h : A.Admissible u g) (hs : Restricts u g A.place v q)
    (a b : Y) :
    Bound u u (v a-v b) (conj g (A.embed (conj q⁻¹ (single a b 1)))) := by
  intro i j hij
  let M := conj g⁻¹ (single j i 1)
  have hm : Bound u u (u j-u i) (conj g M) := by
    rw [show conj g M = single j i 1 from unconj g _]
    exact single_bound j i _
  have ht := hs _ _ (A.acts (A.read M)) _ (h M _ hm)
  have he : conj g (A.embed (conj q⁻¹ (single a b 1))) i j = conj q (A.read M) b a := by
    let N := A.embed (conj q⁻¹ (single a b 1))
    calc
      _ = trace (conj g N * single j i 1) := by simp [N,trace_mul_single]
      _ = trace (N * M) := conj_trace _ _ _
      _ = trace (conj q⁻¹ (single a b 1) * A.read M) := A.paired _ _
      _ = _ := by rw [conj_trace,inv_inv]; simp [trace_single_mul]
  have h₀ := ht b a (he ▸ hij)
  linarith


end Controlled
end Holant.Channel.Filtration