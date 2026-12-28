import FifteenSpanMatrix

/-!
三盏灯直接解码。任何在三岔口满足奇偶约束的表，只需逐行检查三位不全相等。两位有共同的零行时，任何按这两位逐边查表的统一解码都会撞色。
-/
namespace Xinghan.Marked.Contact.Span
open Q

variable {E : Type}
def xy (a b : Bool) : Q :=
  if a then (if b then α₂ else 1) else (if b then α₁ else 0)

def uneven (a b c : Bool) := ¬ (a=b ∧ b=c)
def shade (a b c : Bool) := xy (a ^^ b) (b ^^ c)
def phase : Q → P
  | .exp i => i
  | .dark => .z

theorem read_phase {x : Q} (h : x ≠ 0) : exp (phase x)=x := by
  cases x with
  | dark => exact (h rfl).elim
  | exp i => rfl

theorem uneven_iff (a b c : Bool) : uneven a b c ↔ shade a b c ≠ 0 := by
  unfold uneven
  cases a <;> cases b <;> cases c <;> decide

theorem xy_add (a b d e : Bool) :
    xy (a ^^ d) (b ^^ e) = xy a b + xy d e := by
  cases a <;> cases b <;> cases d <;> cases e <;> rfl

theorem shade_add (a b c d e f : Bool) :
    shade (a ^^ d) (b ^^ e) (c ^^ f) = shade a b c + shade d e f := by
  have h (u v x y : Bool) : (u ^^ v ^^ (x ^^ y)) = (u ^^ x ^^ (v ^^ y)) := by
    cases u <;> cases v <;> cases x <;> cases y <;> rfl
  unfold shade
  rw [h a,h b,xy_add]

def parity (M : Matrix E) (fs : List (Star E)) :=
  ∀ t ∈ fs, ∀ k, M t.2.2 k = (M t.1 k ^^ M t.2.1 k)

def project3 (M : Matrix E) (a b c e : E) := shade (M e a) (M e b) (M e c)
def ok3 (M : Matrix E) (a b c : E) := ∀ e, uneven (M e a) (M e b) (M e c)
def ink3 (M : Matrix E) (a b c e : E) := phase (project3 M a b c e)

theorem read3 {M : Matrix E} {fs : List (Star E)} {a b c}
    (p : parity M fs) (ok : ok3 M a b c) : Proper fs (ink3 M a b c) := by
  intro t u
  have h (e : E) : exp (ink3 M a b c e) = project3 M a b c e :=
    read_phase ((uneven_iff _ _ _).mp (ok e))
  simp only [passes,h,project3,p t u,shade_add,doubleQ]

/-- At a star containing a common zero, the other two signatures coincide.
    An arbitrary map on those signatures has no chance to separate them. -/
def occurs (fs : List (Star E)) (e : E) :=
  ∃ t ∈ fs, t.1=e ∨ t.2.1=e ∨ t.2.2=e

theorem fail_two {M : Matrix E} {fs : List (Star E)} {e a b}
    (p : parity M fs) (m : occurs fs e) (x : M e a=false) (y : M e b=false)
    (f : Bool → Bool → P) : ¬ Proper fs (fun h => f (M h a) (M h b)) := by
  rintro h
  obtain ⟨⟨u,v,w⟩,q,z⟩ := m
  have r := p (u,v,w) q
  obtain ⟨c,d,g⟩ := (sum_zero_iff _ _ _).mp (h (u,v,w) q)
  simp only at z r c d g
  rcases z with rfl|rfl|rfl
  · exact d (by simp [r,x,y])
  · exact g (by simp [r,x,y])
  have ua := r a
  have ub := r b
  rw [x] at ua
  rw [y] at ub
  apply c
  simp_all

end Xinghan.Marked.Contact.Span
