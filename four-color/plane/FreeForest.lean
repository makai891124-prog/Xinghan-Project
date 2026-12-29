import OriginChoice

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V E : Type} {a b : E → V}


/-- Incidence as two endpoint maps. Parallel edges remain distinct.
    Independence means arbitrary binary differences can be prescribed. -/
def IndependentEdges (a b : E → V) : Prop :=
  ∀ r : E → Bool, ∃ f : V → Bool, ∀ e, (f (a e) ^^ f (b e)) = r e

def linkEnds (a b : E → V) (u v : V) : Prop :=
  ∃ e, (u = a e ∧ v = b e) ∨ (u = b e ∧ v = a e)

lemma link_sym (a b : E → V) : ConnectSym (linkEnds a b) := by
  apply connectSym_of_rev
  rintro x y ⟨e,h|h⟩
  · exact connect_of_rel ⟨e,Or.inr h.symm⟩
  · exact connect_of_rel ⟨e,Or.inl h.symm⟩

lemma end_block (a b : E → V) (e : E) :
    block (linkEnds a b) (a e) = block (linkEnds a b) (b e) :=
  (block_eq (link_sym _ _) _ _).mpr (connect_of_rel ⟨e,Or.inl ⟨rfl,rfl⟩⟩)

lemma constant_ends {S : Type} {f : V → S} (hf : ∀ e, f (a e) = f (b e)) :
    ∃ k : Parts (linkEnds a b) → S, ∀ x, k (block (linkEnds a b) x) = f x := by
  let rep := surjInv (block_surj (linkEnds a b))
  refine ⟨fun z => f (rep z), fun x => ?_⟩
  have hh : ∀ u v, connect (linkEnds a b) u v → f u = f v := by
    intro u v h
    induction h with
    | refl => rfl
    | tail _ h ih =>
      apply ih.trans
      rcases h with ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact hf e
      · exact (hf e).symm
  exact hh _ _ ((block_eq (link_sym a b) _ _).mp (surjInv_eq (block_surj _) _))

lemma xor_shift : ∀ p q r : Bool, ((p ^^ r) ^^ (q ^^ r)) = (p ^^ q) := by decide
lemma xor_restore : ∀ p q : Bool, (p ^^ (p ^^ q)) = q := by decide
lemma xor_both : ∀ p q r s : Bool, (p ^^ q) = (r ^^ s) →
    (p ^^ r) = (q ^^ s) := by decide

/-- Reading an arbitrary value at one site in each component and
    prescribing all edge differences are independent choices. -/
def forestCoordinates (h : IndependentEdges a b) :
    ((E → Bool) × (Parts (linkEnds a b) → Bool)) ≃ (V → Bool) := by
  let edgeLift := fun r => Classical.choose (h r)
  have he (r : E → Bool) (e : E) :
      (edgeLift r (a e) ^^ edgeLift r (b e)) = r e := Classical.choose_spec (h r) e
  let join := fun (z : (E → Bool) × (Parts (linkEnds a b) → Bool)) (v : V) =>
      edgeLift z.1 v ^^ z.2 (block (linkEnds a b) v)
  have diff (z : (E → Bool) × (Parts (linkEnds a b) → Bool)) (e : E) :
      (join z (a e) ^^ join z (b e)) = z.1 e := by
    unfold join
    rw [end_block,xor_shift,he]
  refine Equiv.ofBijective join ⟨?_,?_⟩
  · rintro ⟨r,k⟩ ⟨s,t⟩ eq
    have same : r = s := by
      funext e
      simpa only [eq] using (diff (r,k) e).symm.trans (by rw [eq]; exact diff (s,t) e)
    subst s
    have ekt : k = t := by
      funext z
      obtain ⟨x,rfl⟩ := block_surj _ z
      have q := congrFun eq x
      exact (show ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b = c by decide) _ _ _ q
    rw [ekt]
  · intro f
    let r := fun e => f (a e) ^^ f (b e)
    obtain ⟨k,hk⟩ := constant_ends (a := a) (b := b)
      (f := fun v => edgeLift r v ^^ f v) (fun e => xor_both _ _ _ _ (he r e))
    refine ⟨(r,k), funext fun v => ?_⟩
    change (edgeLift r v ^^ k (block _ v)) = _
    rw [hk,xor_restore]

variable [Fintype E] [Fintype V]

def components (a b : E → V) : ℕ := nComp (linkEnds a b) Set.univ

theorem forest_euler (h : IndependentEdges a b) :
    Fintype.card E + components a b = Fintype.card V := by
  have eq := Fintype.card_congr (forestCoordinates h)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    count_parts,← pow_add] at eq
  exact (Nat.pow_right_inj (by decide : 1 < 2)).mp eq

end Xinghan.Plane
