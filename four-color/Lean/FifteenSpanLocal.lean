import FifteenContactIdeal

/-!
预算为两个点。单个三岔口能够看到的全部，等于对角线上三个值、三行是否非零和整张表是否非零。每个开口的有序标架独立选取。
-/
namespace Xinghan.Marked.Contact.Span
open Q

variable {E : Type}
abbrev Matrix (E : Type) := E → E → Bool

def row (M : Matrix E) (e : E) := ∃ f, M e f = true
def awake (M : Matrix E) := ∃ e, row M e
def shadow (M : Matrix E) (v : P → E) : View :=
  ⟨False,fun p => M (v p) (v p) = true,fun p => row M (v (-p)),awake M⟩

/-- The normalized values before, after one, and after two dots.
    These equations are the star/trace laws at budget D=2. -/
structure Root (M : Matrix E) (v : P → E) (R : Signal) where
  clean : Q
  single : E → Q
  pair : E → E → Q
  no_top : ∀ y, ¬R 3 y
  second : ∀ y, R 2 y ↔ clean = y
  first : ∀ y, R 1 y ↔ ∃ e, single e = y
  base : ∀ y, R 0 y ↔ ∃ e f, pair e f = y
  read : ∀ e f, M e f = true ↔ echo (pair e f) = 1
  slot : ∀ e p, pair (v p) e = single e * exp p
  double : ∀ p, pair (v p) (v p) = clean * (exp p * exp p)

theorem avoid_echo (R : Signal) (k : Int) (p : P) :
    Avoid R k p ↔ ∃ u, R k u ∧ echo (u * exp (-p)) = 1 := by
  simp only [← square_exp,face_trace]
  constructor
  · rintro ⟨q,r,d⟩
    exact ⟨exp q,r,q,p,rfl,rfl,d⟩
  rintro ⟨_,f,q,r,rfl,h,d⟩
  cases h
  exact ⟨q,f,d⟩

theorem local_view {M : Matrix E} {v R} (h : Root M v R) : view R = shadow M v := by
  have h3 : Can R 3 .z = False := eq_false (h.no_top _)
  have h2 : Avoid R 2 = (fun p => M (v p) (v p)=true) := by
    funext p
    apply propext
    rw [avoid_echo,h.read,h.double,square_exp]
    simp [h.second]
  have h1 : Avoid R 1 = (fun p => row M (v (-p))) := by
    funext p
    apply propext
    simp only [avoid_echo,h.first,row,h.read,h.slot]
    constructor
    · rintro ⟨_,⟨e,rfl⟩,m⟩
      exact ⟨e,m⟩
    rintro ⟨e,m⟩
    exact ⟨_,⟨e,rfl⟩,m⟩
  have h0 : Avoid R 0 .z = awake M := by
    apply propext
    rw [avoid_echo]
    simp only [h.base,awake,row,h.read,show exp (-P.z)=(1:Q) by rfl,mul1]
    constructor
    · rintro ⟨_,⟨e,f,rfl⟩,m⟩
      exact ⟨e,f,m⟩
    rintro ⟨e,f,m⟩
    exact ⟨_,⟨e,f,rfl⟩,m⟩
  simp only [view,shadow,h3,h2,h1,h0]

def SingleSame (M N : Matrix E) :=
  (∀ e, M e e = N e e) ∧ (∀ e, row M e ↔ row N e)

theorem same_shadow {M N : Matrix E} (s : SingleSame M N) (v : P → E) :
    shadow M v = shadow N v := by
  have h : row M = row N := funext fun e => propext (s.2 e)
  simp only [shadow,awake,h,s.1]

theorem same_kind {M N : Matrix E} {v R S} (s : SingleSame M N)
    (left : Root M v R) (right : Root N v S) : kind R = kind S := by
  rw [kind,kind,local_view left,local_view right,same_shadow s]

theorem same_partner {M N : Matrix E} {v R S T} (s : SingleSame M N)
    (left : Root M v R) (right : Root N v S) (a : Law R) (b : Law S) (t : Law T) :
    Vertex R T ↔ Vertex S T := by
  rw [← ask_ok a t,← ask_ok b t,same_kind s left right]

end Xinghan.Marked.Contact.Span
