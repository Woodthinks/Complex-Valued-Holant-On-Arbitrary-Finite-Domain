import Holant.ResidueIntrinsicRecovery

/-! Transfer a scalar to one participating letter. This turns the
projective partner into an exact witness for the numerical test. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Ready
open Matrix Channel Bundle Oracle.Chart
open scoped Classical MatrixOrder ComplexOrder

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  {f : Config D → ℂ} {h : Ready f} {j : I} {s : Finset I}
  {x : Config D → K}
open Oracle.Chart.Intrinsic
variable {J : I → Type} [∀ i,Fintype (J i)]
  {L : Letters D J K h.Free} {y : Config D → K}

namespace Recovery
variable (R : Recovery h L x y)

include R in
theorem complete (c : h.Circuit j s) {A : EndAt D K j} (line : L.Line j A) :
    ∃ B : ∀ i,EndAt D K i,(∀ i,i ∉ s → B i = 1) ∧
      (∀ i,i ∈ s → L.Line i (B i)) ∧ act x j A = Weyl.kron B *ᵥ x := by
  obtain ⟨i,hi⟩ := c.has_member
  obtain ⟨a,r,nr,rfl⟩ := line
  obtain ⟨B,away,entries,z,nz,eq⟩ := R.partner j s c a
  let scale := fun u : I => if u = i then r * z else (1 : K)
  have prod : ∏ u,scale u = r*z := by simp [scale]
  refine ⟨fun u => scale u • B u,?_,?_,?_⟩
  · intro u hu
    have ne : u ≠ i := fun e => hu (e.symm ▸ hi)
    simp only [scale,ite_eq_right ne,one_smul,away u hu]
  · intro u hu
    exact L.scale (by unfold scale; split; exact mul_ne_zero nr nz; exact one_ne_zero)
      (entries u hu)
  have factor : Weyl.kron (fun u => scale u • B u) = (r*z) • Weyl.kron B := by
    ext
    simp only [Weyl.kron,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,prod]
  rw [factor,Matrix.smul_mulVec,map_smul,eq,smul_smul]

include R in
theorem equivalence (c : h.Circuit j s) (A : EndAt D K j) :
    Seed.Transported x j s A ↔ L.Line j A := by
  refine ⟨R.sound c,fun line => ?_⟩
  obtain ⟨B,away,_,read⟩ := R.complete c line
  obtain ⟨a,r,nr,rfl⟩ := line
  exact ⟨smul_ne_zero nr (L.nonzero j a),B,away,read⟩

include R in
theorem admits (s : Finset I) (c : h.Circuit j s) : Seed.Admits x j s := by
  obtain ⟨a,ns⟩ := L.proper c.free c.dimension
  exact ⟨L.U j a,(R.equivalence c _).mpr (L.member j a),fun z e => ns ⟨z,e⟩⟩

include R in
theorem minimal (fj : h.Free j) (dim : 1 < h.ranks.dim j) :
    Seed.Minimal x j h.Free s ↔ h.Circuit j s :=
  minimal_iff_circuit (R.excludes fj dim) R.admits fj dim

include R in
theorem detected (fj : h.Free j) (A : EndAt D K j) :
    Seed.Detected x j h.Free A ↔ L.Line j A := by
  rcases (Nat.eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := D j)))) with e | dim
  · rw [L.line_of_one e.symm]
    exact ⟨fun t => t.1,fun n => ⟨n,.inl e.symm⟩⟩
  exact detected_iff_line (R.excludes fj dim) R.admits fj dim _ (fun _ c => R.equivalence c) A

end Recovery

end Holant.Pauli.Change.Ready
