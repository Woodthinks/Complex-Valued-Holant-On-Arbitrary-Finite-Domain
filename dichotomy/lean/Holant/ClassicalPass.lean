import Holant.ClassicalRelations
import Holant.ClassicalLocal

/-!
# Successive sums with implicit support

Each pass computes a value program and a support certificate. Its support
can enter a later pass as one extra constraint. In the line-table
application the first pass sums only the registered line labels, and the
second sums the physical blocks. Other variables stay as free slots.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions
open Learning (Catalog)

attribute [local instance] tupleSort

variable {I K : Type} {E : I → Type} [Field K] [DecidableEq K]
  [Fintype I] [DecidableEq I] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
  {n r : ℕ}

def pass (L : Catalog E) (d : ℕ) (base : Constraint E) (cs : Fin n → Constraint E)
    (f : Row E → K) (is : List I) : Cache E K :=
  compute L d (Constraint.joinAll L d (Constraint.withBase base cs)) f is

def twice (L : Catalog E) (d : ℕ) (z : Row E) (cs : Fin n → Constraint E)
    (f : Row E → K) (is : List I) (bs : Fin r → Constraint E)
    (g : Row E → K) (js : List I) : K :=
  let c := pass L d (Constraint.universal z) cs f is
  let c' := pass L d (Constraint.view L c) bs g js
  c'.entry.run g z

namespace Family

variable {σ A : Type} {D : σ → Type} [CommRing A] [IsDomain A]
  [Fintype K] [Fintype σ] [∀ t, Fintype (D t)]
  [∀ t, DecidableEq (D t)]
  {s : I → σ} (C : Family D) (φ : A →+* ℂ) (ρ : A →+* K)
  {p : ℕ} [CharP K p] (hφ : Function.Injective φ)
  (hp : ∀ t, Fintype.card (D t) < p) (ν : RowTestSupply ρ)

local instance tupleEq (s : I → σ) (i : I) :
    DecidableEq ((D ∘ s) i) := inferInstanceAs (DecidableEq (D (s i)))

/-- A certified support is an integral indicator with an effective
completion routine on its reduced support. -/
def Valid (s : I → σ) (c : Constraint (D ∘ s)) : Prop :=
  c.Sound ∧ (C.integral φ).Realizes ρ s c.rel

omit [Fintype σ] [Fintype K] [IsDomain A] [DecidableEq K] [DecidableEq I]
  [∀ t, DecidableEq (D t)] in
theorem valid_top (z : Tuple D s) : C.Valid φ ρ s (Constraint.universal z) := by
  have he : (Constraint.universal z).rel = Set.univ := by ext; simp [Constraint.rel,Constraint.universal]
  exact ⟨Constraint.universal_sound _,by rw [he]; exact (C.integral φ).top ρ s⟩

omit [Fintype σ] [IsDomain A] in
theorem valid_cached (L : Catalog (D ∘ s)) {c : Cache (D ∘ s) K}
    {f g : Tuple D s → K} (hg : C.residue φ ρ s g) (h : Cache.Valid L f g c) :
    C.Valid φ ρ s (Constraint.view L c) := by
  refine ⟨Constraint.view_sound L h,?_⟩
  rw [Constraint.view_rel L h]
  obtain ⟨f',hf',rfl⟩ := hg
  exact (C.integral φ).support ρ hf'

variable (L : Catalog (D ∘ s)) {d : ℕ} (hd : ∀ i, Fintype.card (D (s i)) ≤ d+1)
  {z : Tuple D s} {cs : Fin n → Constraint (D ∘ s)}
  {base : Constraint (D ∘ s)} {f : Tuple D s → K}

include hp hφ hd in
omit [DecidableEq K] [IsDomain A] in
theorem join_valid (hc : ∀ a, C.Valid φ ρ s (cs a)) (hb : C.Valid φ ρ s base) :
    Searches {x | base.test x = true ∧ ∀ a, (cs a).test x = true}
      (Constraint.joinAll L d (Constraint.withBase base cs)) := by
  let cs' := Constraint.withBase base cs
  have hh : ∀ a, C.Valid φ ρ s (cs' a) := by
    simpa [Fin.forall_fin_succ,cs',Constraint.withBase] using And.intro hb hc
  obtain ⟨m,hm⟩ := simultaneous _ ρ hp (C.rectangles φ hφ) (fun _ : Fin (n+1) => I)
    (fun _ => s) (fun a => (cs' a).rel) (fun a => (hh a).2)
  have he : {x | base.test x = true ∧ ∀ a, (cs a).test x = true} =
      {x | ∀ i, (cs' i).test x = true} := Set.ext fun x => (Constraint.withBase_iff x).symm
  rw [he]
  exact Constraint.joinAll_correct L hd (fun a => (hh a).1) hm

include hp hφ hd ν in
theorem pass_correct (hc : ∀ a, C.Valid φ ρ s (cs a)) (hb : C.Valid φ ρ s base)
    (hf : C.residue φ ρ s f)
    (he : ∀ x, f x ≠ 0 ↔ base.test x = true ∧ ∀ a, (cs a).test x = true)
    (is : List I) :
    C.residue φ ρ s (eliminate f is) ∧
      Cache.Valid L f (eliminate f is) (pass L d base cs f is) := by
  have h := C.join_valid φ ρ hφ hp L hd hc hb
  have he' : {x | base.test x = true ∧ ∀ a, (cs a).test x = true} = nz f :=
    Set.ext fun x => (he x).symm
  rw [he'] at h
  exact compute_correct L hd (C.admits φ ρ hφ hp ν L) hf h is

include hp hφ hd ν in
theorem twice_correct {bs : Fin r → Constraint (D ∘ s)} {g : Tuple D s → K}
    (hc : ∀ a, C.Valid φ ρ s (cs a)) (hf : C.residue φ ρ s f)
    (he : ∀ x, f x ≠ 0 ↔ ∀ a, (cs a).test x = true)
    (is : List I) (hb : ∀ a, C.Valid φ ρ s (bs a)) (hg : C.residue φ ρ s g)
    (he' : ∀ x, g x ≠ 0 ↔ eliminate f is x ≠ 0 ∧ ∀ a, (bs a).test x = true)
    (js : List I) :
    twice L d z cs f is bs g js = eliminate g js z := by
  have h1 := C.pass_correct φ ρ hφ hp ν L hd hc (C.valid_top φ ρ z) hf
    (fun x => by simpa [Constraint.universal] using he x) is
  have h2 := C.valid_cached φ ρ L h1.1 h1.2
  have h3 := C.pass_correct φ ρ hφ hp ν L hd hb h2 hg (fun x => by
    rw [he']
    exact and_congr (membership_correct h1.2.search x).symm Iff.rfl) js
  exact congrFun h3.2.entry z

end Family

end Holant.ClassicalSum

