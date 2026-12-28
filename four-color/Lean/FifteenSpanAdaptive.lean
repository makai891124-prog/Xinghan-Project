import FifteenSpanColors

/-!
允许第二次根据第一次读数调整，仍然需要三次。三个始终保留的三岔口，每一处让另一份相容记录恰好整体转动一个角度。任意一个首列总在其中一处全暗。
-/
namespace Xinghan.Marked.Contact.Span
open Q

open Edge
variable {n : Nat}

/-- These three specific vertices of the core survive every extension. -/
def tripleAt (n : Nat) : P → Star (Edge n)
  | .z => (central 8,central 5,central 12)
  | .a => (central 29,central 18,central 19)
  | .b => (central 31,central 25,central 24)

def shift (r : P) (x : Pair) := x.2 = x.1 * exp r

theorem rotations (w : Word n) (r : P) :
    let s := tripleAt n r
    shift r (cast w s.1) ∧ shift r (cast w s.2.1) ∧ shift r (cast w s.2.2) := by
  cases r <;> exact ⟨rfl,rfl,rfl⟩

theorem quotient {u : Pair} (a : u.1≠0) (b : u.2≠0) : ∃ r : P, u.1=exp r*u.2 := by
  obtain ⟨x,y⟩ := u
  cases x with
  | dark => exact (a rfl).elim
  | exp i =>
    cases y with
    | dark => exact (b rfl).elim
    | exp k =>
      exact ⟨i+ -k,by change exp i=exp (i + -k + k); cases i <;> cases k <;> rfl⟩

theorem vanish {u v : Pair} {r : P} (g : u.1=exp r*u.2) (h : shift r v) :
    j v u=false := by
  unfold shift at h
  simp [j,g,h,massoc,echo,Ne.symm one_nz]

theorem blank_at (w : Word n) (a : Edge n) :
    ∃ r : P, let s := tripleAt n r
      table w s.1 a=false ∧ table w s.2.1 a=false ∧ table w s.2.2 a=false := by
  obtain ⟨i,k⟩ := cast_live w a
  obtain ⟨r,d⟩ := quotient i k
  obtain ⟨x,y,z⟩ := rotations w r
  exact ⟨r,vanish d x,vanish d y,vanish d z⟩

theorem small_image (f : Bool → P) (a b c : Bool) : ¬distinct (f a) (f b) (f c) := by
  cases a <;> cases b <;> cases c <;> simp [distinct]

/-- The second bit may be ANY function of the edge and the first answer,
    and even use data beyond the table. The output has to use the same
    binary decision tree at every edge. -/
theorem two_steps {fs : List (Star (Edge n))}
    (keep : ∀ r, tripleAt n r ∈ fs)
    (w : Word n) (a : Edge n) (k : Bool → Edge n → Bool) (f : Bool → Bool → P) :
    ¬ Proper fs (fun e => f (table w e a) (k (table w e a) e)) := by
  intro h
  obtain ⟨r,x,y,z⟩ := blank_at w a
  have p := h _ (keep r)
  simp only [passes,x,y,z,sum_zero_iff] at p
  exact small_image _ _ _ _ p

end Xinghan.Marked.Contact.Span
