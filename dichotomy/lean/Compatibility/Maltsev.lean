import ComplexCSP.Structure.MaltsevCSPWitness
import Holant.ClassicalTransitions

/-!
# CountingLib witnesses as unary transition certificates

The one-sorted input uses Chenghua Liu's CountingLib
(ComplexCSP.Structure.MaltsevWitness). A coherent lookup witness already
contains the two rows needed at every fork. Store their unary translations
once and then answer repeated pinning queries with the many-sorted routine
of §6, without passing the ternary operation to the pinning code.
-/

set_option autoImplicit false

namespace Holant.Compatibility.Maltsev

open ComplexCSP.MaltsevRelations ComplexCSP.MaltsevWitness
open Holant.Transitions Holant.ClassicalSum

variable {d n : ℕ}

abbrev Sorts (d n : ℕ) : Fin n → Type := fun _ => Fin d

def order (n : ℕ) : OrderOf (Fin n) := finCongr (Fintype.card_fin n).symm

def keys (d n : ℕ) : List (Key (Sorts d n)) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange d).flatMap fun a => (List.finRange d).map fun b => ⟨i,a,b⟩

theorem keys_complete (k : Key (Sorts d n)) : k ∈ keys d n := by
  obtain ⟨i,a,b⟩ := k
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr
    ⟨a,List.mem_finRange a,List.mem_map.mpr ⟨b,List.mem_finRange b,rfl⟩⟩⟩

variable (m : Operation (Fin d)) (W : Code (Fin d) n)

def transition (u v : Tuple (Fin d) n) : Table (Sorts d n) :=
  fun p => m (p.2,view u p.1,view v p.1)

def lookup (k : Key (Sorts d n)) : Option (Table (Sorts d n)) := do
  let u ← W.lookup k.1 k.2.1
  let v ← W.lookup k.1 k.2.2
  return transition m u v

def certificate : Certificate (Sorts d n) where
  seed := W.seed.map view
  maps := (keys d n).filterMap (lookup m W)

theorem size : (certificate m W).maps.length ≤ (keys d n).length :=
  List.length_filterMap_le _ _

variable {m W} {R : Set (Fin n → Fin d)}

theorem valid (hR : Preserves m R) (hW : Correct W R)
    {k : Key (Sorts d n)} {f : Table (Sorts d n)} (hf : lookup m W k = some f) :
    f ∈ admissible R R := by
  unfold lookup at hf
  cases hu : W.lookup k.1 k.2.1 with
  | none => simp [hu] at hf
  | some u =>
    cases hv : W.lookup k.1 k.2.2 with
    | none => simp [hu,hv] at hf
    | some v =>
      have he : transition m u v = f := by simpa [hu,hv] using hf
      subst f
      exact fun x hx => hR x hx _ (hW.lookup_sound _ _ _ hu).1 _ (hW.lookup_sound _ _ _ hv).1

theorem represents (hm : IsMaltsev m) (hR : Preserves m R) (hW : Correct W R) :
    Represents (order n) (certificate m W) R := by
  constructor
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hx
    exact hW.seed_sound u hu
  · intro h
    obtain ⟨u,hu⟩ := hW.seed_complete h
    exact ⟨view u,by simp only [certificate,hu,Option.map_some]⟩
  · intro f hf
    obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp hf
    exact valid hR hW hk
  · intro i a b h
    obtain ⟨x,hx,y,hy,hp,ha,hb⟩ := h
    obtain ⟨u,hu⟩ := hW.lookup_complete i x hx
    obtain ⟨v,hv⟩ := hW.lookup_complete i y hy
    rw [ha] at hu
    rw [hb] at hv
    have hF : ComplexCSP.MaltsevWitness.Fork R i a b := ⟨x,hx,y,hy,hp,ha,hb⟩
    have huv := hW.coherent i a b u v hF hu hv
    refine ⟨transition m u v,List.mem_filterMap.mpr ⟨⟨i,a,b⟩,keys_complete _,?_⟩,?_,?_⟩
    · simp [lookup,hu,hv]
    · intro j hj c
      change m (c,view u j,view v j) = c
      rw [huv j hj,hm.1]
    · change m (a,view u i,view v i) = b
      rw [(hW.lookup_sound _ _ _ hu).2,(hW.lookup_sound _ _ _ hv).2,hm.2]

def uniform (n : ℕ) (hm : IsMaltsev m) : Malcev (Sorts d n) where
  op _ x y z := m (x,y,z)
  left _ a b := hm.2 b a
  right _ := hm.1

def pinning (m : Operation (Fin d)) (W : Code (Fin d) n) :=
  search (order n) (certificate m W) (keys d n) (List.finRange n)

theorem pinning_correct (hm : IsMaltsev m) (hR : Preserves m R) (hW : Correct W R) :
    Searches R (pinning m W) :=
  search_correct (order n) _ _ (List.finRange n) List.mem_finRange keys_complete
    (represents hm hR hW) (m := uniform n hm)
    (fun x y z hx hy hz => hR x hx y hy z hz)

/-- End-to-end compilation of an explicitly tabulated, one-sorted CSP. -/
def compile (m : Operation (Fin d)) (a : Fin d) (cs : List (FiniteConstraint d n)) :=
  certificate m (construct m a cs).toCode

theorem compile_correct (hm : IsMaltsev m) (a : Fin d) (cs : List (FiniteConstraint d n))
    (hcs : TablesPreserved m cs) :
    Represents (order n) (compile m a cs) {x | Satisfies cs x} :=
  represents hm (satisfies_preserved cs hcs) (construct_correct hm a cs hcs)

theorem queries_correct (hm : IsMaltsev m) (a : Fin d) (cs : List (FiniteConstraint d n))
    (hcs : TablesPreserved m cs) :
    Searches {x | Satisfies cs x} (pinning m (construct m a cs).toCode) :=
  pinning_correct hm (satisfies_preserved cs hcs) (construct_correct hm a cs hcs)

end Holant.Compatibility.Maltsev

#print axioms Holant.Compatibility.Maltsev.size
#print axioms Holant.Compatibility.Maltsev.represents
#print axioms Holant.Compatibility.Maltsev.pinning_correct
#print axioms Holant.Compatibility.Maltsev.compile_correct
#print axioms Holant.Compatibility.Maltsev.queries_correct
