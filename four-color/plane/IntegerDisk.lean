import EqualBatches

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}

def viaEdges (H : Finset (V × V)) (v w : V) := (v,w) ∈ H ∨ (w,v) ∈ H

lemma symmetric_parts (a : ∀ ⦃v w⦄, A v w → A w v) : Equivalence (connect A) := by
  refine ⟨connect_refl,?_,connect_trans⟩
  intro v w p
  induction p with
  | refl => exact connect_refl _
  | tail _ h ih => exact connect_trans (connect_of_rel (a h)) ih

lemma via_iff :
    joined H f ↔ ∀ ⦃v w⦄, connect (viaEdges H) v w → f v = f w := by
  constructor
  · intro t v w p
    induction p with
    | refl => rfl
    | @tail r s _ h ih =>
      rcases h with h|h
      · exact ih.trans (t (r,s) h)
      · exact ih.trans (t (s,r) h).symm
  · exact fun t e h => t (connect_of_rel (.inl h))

lemma indicator_expansion (E : Finset (V × V)) (f : V → Hue) :
    (if unlike E f then (1 : ℤ) else 0) =
      ∑ H ∈ E.powerset, if joined H f then (-1 : ℤ) ^ H.card else 0 := by
  let k := fun (e : V × V) => if f e.1 = f e.2 then (-1 : ℤ) else 0
  trans ∏ e ∈ E, (1 + k e)
  · unfold unlike
    have q : (∏ e ∈ E, if f e.1 ≠ f e.2 then (1 : ℤ) else 0) =
        ∏ e ∈ E, (1 + k e) := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases d : f e.1 = f e.2
      · simp [k,d]
      · simp [k,d]
    rw [← q,Finset.prod_boole]
    split <;> rfl
  · rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro H _
    unfold k joined
    rw [Finset.prod_ite_zero,Finset.prod_const]
    split <;> rfl

variable [Fintype V]

def equalRows (H : Finset (V × V)) : Tables V := Finset.univ.filter (joined H)

def validRows (E : Finset (V × V)) : Tables V := Finset.univ.filter (unlike E)

lemma equal_flat (H : Finset (V × V)) : FlatBatch (connect (viaEdges H)) (equalRows H) := by
  refine ⟨symmetric_parts (fun _ _ h => h.symm),?_⟩
  intro f
  simp only [equalRows,Finset.mem_filter,Finset.mem_univ,true_and,via_iff]

theorem weighted_inclusion (E : Finset (V × V)) (g : (V → Hue) → ℤ) :
    (∑ f ∈ validRows E, g f) =
    ∑ H ∈ E.powerset, (-1 : ℤ) ^ H.card * ∑ f ∈ equalRows H, g f := by
  unfold validRows equalRows
  simp only [Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm (s:=E.powerset)]
  apply Finset.sum_congr rfl
  intro f _
  have q := congrArg (fun a : ℤ => a * g f) (indicator_expansion E f)
  simp only [Finset.sum_mul,ite_mul,one_mul,zero_mul] at q
  simpa only [mul_ite,mul_zero] using q

def edgeDisk (u : I → V) (H : Finset (V × V)) :=
  pullDisk (connect (viaEdges H)) u

def diskWeight (u : I → V) (H : Finset (V × V)) :=
  (-1 : ℤ) ^ H.card * baseCount u (equalRows H)

end Xinghan.Plane
