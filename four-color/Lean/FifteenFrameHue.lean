import FifteenFrameTint

/-!
只要求输出一种与两面操作相容的颜色。用三对指定实边的同色关系区分相同询问类型内的方向。跨类型时确有同一颜色服务两张不同表。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

/-- The visible answer only needs to agree up to a single global renaming. -/
def Fits (s : State n) (out : Edge n → P) :=
  ∃ v, ∀ i k, out i=out k ↔ sample s v i=sample s v k

def signature (f : Face) (v : Bool) :=
  let same (a b : Core) := decide (tone f v a=tone f v b)
  (same 12 17,same 14 16,same 15 34)

theorem signature_unique (f g : Face) (v u : Bool) (t : parity f=parity g)
    (h : signature f v=signature g u) : f=g := by
  revert t h f g v u
  decide

theorem word_test (f : Face) (w : Word n) (v : Bool) (i : Fin n) :
    sample (f,w) v (tap i)=sample (f,w) v (central 8) ↔ w i=true := by
  have a : ∀ f x v, tone f v (selectArm 4 8 x)=tone f v 8 ↔ x=true := by decide
  simp only [sample]
  rw [lift];exact a _ _ _

theorem coherence {x y : State n} {out} (p : parity x.1=parity y.1)
    (u : Fits x out) (v : Fits y out) : x=y := by
  rcases x with ⟨f,w⟩
  rcases y with ⟨g,z⟩
  obtain ⟨a,i⟩ := u
  obtain ⟨b,k⟩ := v
  have h r s := (i r s).symm.trans (k r s)
  have c (r s : Core) : decide (tone f a r=tone f a s)=decide (tone g b r=tone g b s) :=
    decide_eq_decide.mpr (h (central r) (central s))
  have e := signature_unique f g a b p
    (Prod.ext (c 12 17) (Prod.ext (c 14 16) (c 15 34)))
  have l : w=z := by
    funext j
    apply Bool.eq_iff_iff.mpr
    exact (word_test f w a j).symm.trans ((h _ _).trans (word_test g z b j))
  rw [l,e]

/-- One actual output can serve two different tables. -/
theorem twin_color (w : Word n) :
    sample (0,w) false=sample (3,w) false ∧
    read (0,w) (fixed n 4 4)≠read (3,w) (fixed n 4 4) := by
  have h : ∀ i, tone 0 false i=tone 3 false i := by decide
  exact ⟨funext fun e => h (old w e),show grid 0 4 4≠grid 3 4 4 by decide⟩


def Outputs (e : Nat) (s : List (Query n)) :=
  ∀ r : List Bool, r.length=s.length → ∃ out : Edge n → P, ∀ x, misses x s r≤e →
    Proper (web n) out ∧ Fits x out

theorem suffice {e} {s : List (Query n)} (h : Unique e s) : Outputs e s := by
  intro r k
  by_cases u : ∃ x, misses x s r≤e
  · obtain ⟨x,a⟩ := u
    refine ⟨sample x false,fun y b => ?_⟩
    rw [←h x y r k a b]
    exact ⟨paints _ _,false,fun _ _ => Iff.rfl⟩
  exact ⟨fun _ => .z,fun x b => (u ⟨x,b⟩).elim⟩

theorem necessary {e} {s : List (Query n)} (h : Outputs e s) : Narrow (2*e+1) s := by
  intro x y p u
  apply Nat.le_of_not_gt;intro k
  obtain ⟨r,t,a,b⟩ := overlap (x:=x) (y:=y) (s:=s) (i:=e) (k:=e) (by omega)
  obtain ⟨out,f⟩ := h r t
  exact u (coherence p (f x a).2 (f y b).2)

theorem fixed_color (g : 0<n) (e t : Nat) :
    (∃ s : List (Query n), Outputs e s ∧ s.length≤t) ↔ fee n e≤t := by
  constructor
  · rintro ⟨s,a,b⟩
    cases e with
    | zero => exact Nat.le_trans (clean_need (necessary a)) b
    | succ e =>
      rw [fee,ite_eq_right (by omega)]
      exact Nat.le_trans (fixed_need g (necessary a)) b
  intro h
  obtain ⟨s,u,l⟩ := (fixed_exact g e t).mpr h
  exact ⟨s,suffice u,l⟩

end Xinghan.Marked.Contact.Span.Echo.Compass
