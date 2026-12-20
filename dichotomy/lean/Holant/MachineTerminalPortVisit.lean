import Holant.MachineTerminalPortNativeProbe
import Holant.MachineRouteProjectiveProbe

/-! The actual local primal table supplies a pure visit and its inverse.
All independently selected port sectors come from the route query. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Physical Oracle Oracle.Book Oracle.Chart Oracle.Chart.Weyl
  Oracle.Transfer Pauli.Change
open scoped Classical

variable {X D I : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  {enc : X → Word} {S : X → Data D}
  {L Ω : X → Type} [∀ x,Field (L x)] [∀ x,Algebra (S x).K (L x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (L x) (Ω x)]
  {f : Oracle.Index L} {b d : ℕ} [NeZero b] [NeZero d]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (L w.1)}
  (F : SectorFrames ((wireIndex S).inspect enc) (f.pull Sigma.fst) P)
  (v : ∀ x,(S x).W) (sector : ∀ x,(S x).I (v x) → Fin b)
  (word : ∀ x,Config A → (S x).I (v x) → Fin (Fintype.card D))
  (i j : I) (different : i ≠ j) (align : A i ≃ A j)

theorem InputData.read_terminal_port_pure_visit (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) f)
    (node : Read enc (fun x => (S x).nodes) v)
    (labels : Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin b))) sector)
    (letters : ∀ z : Config A,Read enc (fun x => functions ((S x).pos (v x))
      (fun _ => Book.fixed (Fin (Fintype.card D)))) (fun x => word x z))
    (live : ∀ x,terminalPortNativeKet F v sector word x ≠ 0)
    (U : ∀ x t,Matrix (A t) (A t) (Ω x)) (Uinv : ∀ x t,Matrix (A t) (A t) (Ω x))
    (inverse : ∀ x t,U x t * Uinv x t = 1 ∧ Uinv x t * U x t = 1)
    (g : ∀ x,Config A → Ω x) (B : ∀ x,Matrix (A i) (A j) (Ω x))
    (Bback : ∀ x,Matrix (A i) (A i) (Ω x))
    (paired : ∀ x,(B x).submatrix id align * Bback x = 1 ∧ Bback x * (B x).submatrix id align = 1)
    (base : X → Config A) (pivot : ∀ x,B x (base x i) (base x j) ≠ 0)
    (cut : ∀ x (u w : Config A), (∀ t,t ≠ i → t ≠ j → u t = w t) →
      g x u * B x (w i) (w j) = g x w * B x (u i) (u j))
    (table : ∀ x,∃ c : Ω x,(algebraMap (L x) (Ω x)) ∘ terminalPortNativeKet F v sector word x =
      c • (kron (U x) *ᵥ g x))
    {P₀ Q₀ : ∀ x,Matrix (Fin d) (Fin d) (L x)}
    {s : ∀ x,SlotLift (P₀ x) (A i)} {t : ∀ x,SlotLift (Q₀ x) (A i)}
    {active pure : X → Bool} (ha : Tests enc active) (hp : Tests enc pure)
    {source target : X → Fin b} (hs : Tape enc (fun _ => Tape.number) source)
    (ht : Tape enc (fun _ => Tape.number) target)
    (p : MatRead enc f P₀) (q : MatRead enc f Q₀)
    (su : MatRead enc f (fun x => (s x).U)) (sv : MatRead enc f (fun x => (s x).V))
    (tu : MatRead enc f (fun x => (t x).U)) (tv : MatRead enc f (fun x => (t x).V)) :
    ∃ (z : X → PairRest (D := A) i j) (N : ∀ x,Matrix (A i) (A i) (L x)),
      (∀ x,let R := (readPairColumn i j different (terminalPortNativeKet F v sector word x) (z x)).submatrix id align
        R * N x = 1 ∧ N x * R = 1) ∧
      (∀ x, ∃ c : Ω x, c ≠ 0 ∧
        (readPairColumn i j different (terminalPortNativeKet F v sector word x) (z x)).map
          (algebraMap (L x) (Ω x)) = c • (U x i * B x * (U x j)ᵀ)) ∧
      Tape enc (fun x => Tape.opt (keyCode (f.scalar x)))
        (fun x => let R := (readPairColumn i j different (terminalPortNativeKet F v sector word x) (z x)).submatrix id align
          routeVisitKey (active x) (pure x) (source x) (target x) (P₀ x) (Q₀ x)
            ((s x).bridge (t x) R (N x)) ((t x).bridge (s x) (N x) R)) := by
  obtain ⟨z,_,read,projective⟩ := h.read_terminal_port_native_pair_projective F v sector word
    extension node labels letters (fun x => algebraMap (L x) (Ω x)) i j different live U g B base pivot cut table
  let R (x : X) := (readPairColumn i j different (terminalPortNativeKet F v sector word x) (z x)).submatrix id align
  have readR : MatRead enc f R := fun a b => read a (align b)
  have fit (x : X) : ∃ (M N U₀ U₁ V₀ V₁ : Matrix (A i) (A i) (Ω x)) (c : Ω x),
      (R x).map (algebraMap (L x) (Ω x)) = c • (U₀ * M * V₀) ∧ c ≠ 0 ∧
      U₀ * U₁ = 1 ∧ U₁ * U₀ = 1 ∧ V₀ * V₁ = 1 ∧ V₁ * V₀ = 1 ∧ M * N = 1 ∧ N * M = 1 := by
    obtain ⟨c,hc,eq⟩ := projective x
    let V₀ := ((U x j)ᵀ).submatrix align align
    let V₁ := ((Uinv x j)ᵀ).submatrix align align
    have right : V₀ * V₁ = 1 := by
      unfold V₀ V₁
      rw [Matrix.submatrix_mul_equiv,← Matrix.transpose_mul,(inverse x j).2,
        Matrix.transpose_one,Matrix.submatrix_one_equiv]
    have left : V₁ * V₀ = 1 := by
      unfold V₀ V₁
      rw [Matrix.submatrix_mul_equiv,← Matrix.transpose_mul,(inverse x j).1,
        Matrix.transpose_one,Matrix.submatrix_one_equiv]
    refine ⟨(B x).submatrix id align,Bback x,U x i,Uinv x i,V₀,V₁,c,?_,hc,
      (inverse x i).1,(inverse x i).2,right,left,(paired x).1,(paired x).2⟩
    change ((readPairColumn i j different (terminalPortNativeKet F v sector word x) (z x)).map
      (algebraMap (L x) (Ω x))).submatrix id align = _
    rw [eq]
    have prod : (U x i * B x * (U x j)ᵀ).submatrix id align =
        U x i * (B x).submatrix id align * V₀ := by
      rw [Matrix.submatrix_mul _ _ id align align align.bijective,
        Matrix.submatrix_mul _ _ id id align Function.bijective_id,Matrix.submatrix_id_id]
    exact congrArg (fun T => c • T) prod
  obtain ⟨N,pair,output⟩ := read_projective_probe_visit extension.field readR fit ha hp hs ht p q su sv tu tv
  exact ⟨z,N,pair,projective,output⟩

end Holant.Channel.Filtration.Data
