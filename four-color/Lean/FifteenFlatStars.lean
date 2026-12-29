import FifteenFlatProbes

/-!
单球面等号在三价网上的后果。三个方向若分别能灭，取对应三份投影的异或就把同一顶点的三条边全灭。
-/
namespace Xinghan.Marked.Flat

open Sector
variable {ι : Type}

def star (s : Table ι) (a b c : ι) :=
  ∀ x ∈ s, (x a ^^ x b ^^ x c)=false ∧ (x a=true ∨ x b=true)

def thick (s : Table ι) (e : ι) := ∀ x ∈ s, x e=true
def moves (s : Table ι) (e : ι) := ∃ x ∈ s, ∃ y ∈ s, x e≠y e
def opposite (s : Table ι) (a b : ι) := ∀ x ∈ s, x a≠x b

theorem rotate {s : Table ι} {a b c} (h : star s a b c) : star s b c a := by
  intro u p
  have t := h _ p
  cases r : u a <;> cases q : u b <;> cases l : u c <;> simp_all

theorem missing {s : Table ι} {a b c} (h : star s a b c) (f : ¬thick s a) :
    ∃ x ∈ s, x a=false ∧ x b=true ∧ x c=true := by
  have r : ∃ x ∈ s, x a=false := by
    apply Classical.byContradiction
    intro n;apply f
    intro x p
    cases v : x a
    · exact False.elim (n ⟨x,p,v⟩)
    rfl
  obtain ⟨x,p,e⟩ := r
  have t := h _ p
  exact ⟨x,p,e,by simp_all;grind⟩

theorem common {s : Table ι} {a b c} (f : affine s) (h : star s a b c) :
    thick s a ∨ thick s b ∨ thick s c := by
  by_cases v : thick s a
  · exact .inl v
  by_cases w : thick s b
  · exact .inr (.inl w)
  refine .inr (.inr (Classical.byContradiction fun u => ?_))
  obtain ⟨x,p,j,k,_⟩ := missing h v
  obtain ⟨y,q,l,_,m⟩ := missing (rotate h) w
  obtain ⟨z,r,_,n,o⟩ := missing (rotate (rotate h)) u
  have := (h _ (f x p y q z r)).2
  simp [fourth,plus,j,k,l,m,n,o] at this


theorem fixed {s : Table ι} {e} (f : thick s e) : ¬moves s e := by
  rintro ⟨x,u,y,v,k⟩
  exact k ((f x u).trans (f y v).symm)

theorem cross {s : Table ι} {a b c} (h : star s a b c) (q : thick s c) :
    opposite s a b := by
  intro x u
  have t := (h x u).1
  rw [q x u] at t
  cases p : x a <;> cases r : x b <;> simp_all

theorem further {s : Table ι} {a b} (h : opposite s a b) (p : moves s a) :
    moves s b := by
  obtain ⟨x,u,y,v,l⟩ := p
  have r : ∀ a b c d : Bool, a≠b → c≠d → a≠c → b≠d := by decide
  exact ⟨x,u,y,v,r _ _ _ _ (h x u) (h y v) l⟩

theorem continue_on {s : Table ι} {a b c} (f : affine s) (h : star s a b c)
    (p : moves s a) :
    (moves s b ∧ opposite s a b ∧ thick s c ∧ ¬moves s c) ∨
    (moves s c ∧ opposite s a c ∧ thick s b ∧ ¬moves s b) := by
  rcases common f h with d|d|d
  · exact False.elim (fixed d p)
  · have q : opposite s a c := fun x u => Ne.symm (cross (rotate (rotate h)) d x u)
    exact .inr ⟨further q p,q,d,fixed d⟩
  have q := cross h d
  exact .inl ⟨further q p,q,d,fixed d⟩

theorem eight_star {s : Table ι} {a b c} (h : star s a b c) (f : s.Nodup)
    (p : silent s 2) (m : s.length=8) : thick s a ∨ thick s b ∨ thick s c :=
  common ((at_limit f a b (fun x u => (h x u).2) (by decide) m).mp p) h

end Xinghan.Marked.Flat
