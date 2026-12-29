import FifteenSectorBudget

/-!
二进制消元标签。若一组厚行的异或化成了薄行的组合，组合的奇偶在所有允许的提升上相同。
-/
namespace Xinghan.Marked.Sector

abbrev Mask (ι : Type) := ι → Bool
def zero {ι} : Mask ι := fun _ => false
def plus {ι} (a b : Mask ι) : Mask ι := fun i => a i ^^ b i

structure Tag (ι : Type) where
  mask : Mask ι
  bit : Bool

variable {ι : Type}
def Tag.sum (x y : Tag ι) : Tag ι := ⟨plus x.mask y.mask,x.bit ^^ y.bit⟩

/-- No list of solutions or inversion algorithm is needed to transport a tag. -/
def Linear (f : Mask ι → Bool) := f zero=false ∧ ∀ a b, f (plus a b)=(f a ^^ f b)

def honest (f : Mask ι → Bool) (p : Tag ι) := f p.mask=p.bit

theorem eliminate {f : Mask ι → Bool} {x y : Tag ι}
    (l : Linear f) (a : honest f x) (b : honest f y) : honest f (x.sum y) := by
  simp only [honest,Tag.sum,l.2]
  unfold honest at *;rw [a,b]

/-- A tag is justified if it comes from thin rows by binary row operations. -/
inductive Comb (s : List (Mask ι)) : Tag ι → Prop where
  | thin {x} : x ∈ s → Comb s ⟨x,true⟩
  | nil : Comb s ⟨zero,false⟩
  | both {x y} : Comb s x → Comb s y → Comb s (x.sum y)

theorem tag_correct {s : List (Mask ι)} {p} {f}
    (c : Comb s p) (h : Linear f) (e : ∀ v ∈ s, f v=true) : honest f p := by
  induction c with
  | nil => exact h.1
  | thin a => exact e _ a
  | both _ _ i j => exact eliminate h i j

theorem impossible {s : List (Mask ι)} (c : Comb s ⟨zero,true⟩) :
    ¬∃ f, Linear f ∧ ∀ v ∈ s, f v=true := by
  rintro ⟨f,h,e⟩
  have t : f zero=true := tag_correct c h e
  simp [h.1] at t

def join : List (Mask ι) → Mask ι
  | [] => zero
  | x::xs => plus x (join xs)

theorem count_bit (s : List (Mask ι)) {f} (l : Linear f) :
    f (join s)=decide ((s.map f).count true%2=1) := by
  induction s with
  | nil => simp [join,l.1]
  | cons a s ih =>
    rw [join,l.2,ih,List.map_cons,List.count_cons]
    cases f a <;> simp
    apply Bool.eq_iff_iff.mpr
    simp;omega

theorem thick_parity {s : List (Mask ι)} {b : Bool} {f}
    (block : List (Mask ι)) (c : Comb s ⟨join block,b⟩)
    (h : Linear f) (e : ∀ v ∈ s, f v=true) :
    b=decide ((block.map f).count true%2=1) := by
  have u : f (join block)=b := tag_correct c h e
  exact u.symm.trans (count_bit _ h)

end Xinghan.Marked.Sector
