import Holant.ScalarCoverPacketPull
/-! Pull back the measured projector through the selected frame at a
real axis. The ordinal convention of the packet reader agrees with the
letter equivalence of the full configuration. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)


open Channel Channel.Filtration.Physical Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq
variable (q : Data.HeadRequest (terminalData T G ρ e i₀ z)) (slot : Fin (Fintype.card D))
  (j : Cut.Used (heads.P q))
local notation "grid₀" => (terminalHead model q).U
local notation "frame₀" => (terminalFrame model q)
local notation "count₀" => (heads.pointCount q.1 q.2 slot j.val)
local notation "letter₀" => (ShapeLetter (joint.selectedShape q j.val j.property) slot)
local notation "state₀" => (⟨q,j.property⟩ : JointFrame.Book.Active (fun w => heads.P w j.val))


local notation "shape₀" => (joint.selectedShape q j.val j.property)
local notation "map₀" => ((θ q.1).toRingHom)
local notation "u₀" => (((joint.books j.val).U (state₀)).map (map₀))
local notation "v₀" => (((joint.books j.val).V (state₀)).map (map₀))

private theorem map_submatrix_eq {α β γ δ : Type} (M : Matrix α α β) (f : β → γ)
    (u : δ → α) :
    (M.submatrix u u).map f = (M.map f).submatrix u u := rfl

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i,Fintype (A i)]
  (number : I ↪ Fin (Fintype.card D)) (letter : ∀ i,A i ≃ ShapeLetter (joint.selectedShape q j.val j.property) (number i))
  (word : (∀ i,A i) ≃ ShapeWord (joint.selectedShape q j.val j.property))
  (coordinates : ∀ y i,word y (number i) = letter i (y i))
  (padding : ∀ t,(∀ i,number i ≠ t) → Subsingleton (ShapeLetter (joint.selectedShape q j.val j.property) t))
  (i : I)

local notation "u₁" => ((u₀).submatrix id word)
local notation "v₁" => ((v₀).submatrix word id)
local notation "left₁" => (stack (u₁) (v₁) * slotEmbedding (A:=A) (K:=Ω q.1) i)
local notation "right₁" => (slotReadback (A:=A) (K:=Ω q.1) i * stack (v₁) (u₁))

include coordinates padding in
omit [∀ x,Fintype (J x)] in
theorem pointRead_pull {n r : ℕ} (line : Fin r → Relay.Label (Fin n) (J q.1))
    (spin : A i ≃ Fin n) (ordinal : ∀ z,(spin z).val = (letter i z).val)
    (reading : heads.pointRead joint q (number i) j line) :
    ∃ e : Fin r ≃ Fin (heads.pointCount q.1 q.2 (number i) j.val),
      ∀ t,∃ Q : Relay.Label D (J q.1),heads.pointHolds q (number i) j (e t) Q ∧
        ((line t).map (map₀)).submatrix (spin.prodCongr spin) (spin.prodCongr spin) =
          (right₁) * Q.map (map₀) * (left₁) := by
  obtain ⟨e,u,h,lineAt⟩ := reading
  refine ⟨e,fun t => ?_⟩
  obtain ⟨Q,read,measured⟩ := lineAt t
  refine ⟨Q,read,?_⟩
  have eq (z : A i) : u (spin z) = letter i z := Fin.ext ((h (spin z)).trans (ordinal z))
  have pair : (u.prodCongr u) ∘ (spin.prodCongr spin) = ⇑((letter i).prodCongr (letter i)) := by
    funext ⟨a,b⟩
    exact Prod.ext (eq a) (eq b)
  rw [measured,map_submatrix_eq,Matrix.submatrix_submatrix,pair]
  let _ (u : Fin d) : Nonempty (ShapeLetter (shape₀) u) :=
    ⟨⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
  refine (congrArg (fun M : Relay.Label (ShapeLetter (shape₀) (number i)) (Ω q.1) =>
    M.submatrix ((letter i).prodCongr (letter i)) ((letter i).prodCongr (letter i)))
    (packet_pull_map (A:=ShapeLetter (shape₀)) (map₀) (number i)
      ((joint.books j.val).U (state₀)) ((joint.books j.val).V (state₀)) Q)).trans ?_
  exact pull_head_label number letter word coordinates padding (u₀) (v₀) i (Q.map (map₀))

end Holant.Oracle.Modular.TerminalProjectors
