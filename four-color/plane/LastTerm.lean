import BothBands

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {n : ℕ}

def endHeight (B F : Fin n → Bool) :=
  (∑ j, flagValue (F j)) - ∑ j, flagValue (B j)

def putLast (B : Fin n → Bool) (b : Bool) := Fin.snoc (α:=fun _ => Bool) B b

lemma last_put (B : Fin n → Bool) (b : Bool) : putLast B b (Fin.last n) = b := by
  simp [putLast]

lemma before_put (B : Fin n → Bool) (b : Bool) (i : Fin n) :
    putLast B b i.castSucc = B i := by
  simp [putLast]

lemma last_split (n : ℕ) :
    (Finset.univ : Finset (Fin (n+1))).erase (Fin.last n) =
      Finset.univ.image (Fin.castSucc : Fin n → Fin (n+1)) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact iff_of_false (Finset.notMem_erase _ _)
      (fun h => by obtain ⟨k,_,t⟩ := Finset.mem_image.mp h; exact Fin.castSucc_ne_last k t)
  · exact iff_of_true (Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j,Finset.mem_univ _⟩)
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))

lemma sum_last_term (f : Fin (n+1) → ℤ) :
    (∑ i, f i) = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) := by
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ (Fin.last n)),last_split,
    Finset.sum_image (fun _ _ _ _ e => Fin.castSucc_injective _ e)]

lemma prod_last_term (f : Fin (n+1) → ℤ) :
    (∏ i, f i) = (∏ i : Fin n, f i.castSucc) * f (Fin.last n) := by
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ (Fin.last n)),last_split,
    Finset.prod_image (fun _ _ _ _ e => Fin.castSucc_injective _ e)]

lemma height_old (B F : Fin n → Bool) (b f : Bool) (i : Fin n) :
    beforeHeight (putLast B b) (putLast F f) i.castSucc = beforeHeight B F i := by
  simp [beforeHeight,sum_last_term,not_lt_of_ge (Fin.le_last _),
    before_put]

lemma height_new (B F : Fin n → Bool) (b f : Bool) :
    beforeHeight (putLast B b) (putLast F f) (Fin.last n) = endHeight B F := by
  simp [beforeHeight,endHeight,sum_last_term,Fin.castSucc_lt_last,before_put]

lemma height_update (B F : Fin n → Bool) (b f : Bool) :
    endHeight (putLast B b) (putLast F f) = endHeight B F + flagValue f - flagValue b := by
  simp only [endHeight,sum_last_term,last_put,before_put]
  omega

lemma weight_update (B F : Fin n → Bool) (b f : Bool) :
    signatureWeight (putLast B b) (putLast F f) =
      signatureWeight B F * (if b then -endHeight B F else endHeight B F + 2) := by
  simp only [signatureWeight,prod_last_term,localFactor,height_new,height_old,before_put,last_put]

end Xinghan.Plane
