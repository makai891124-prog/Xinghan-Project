import FifteenAtlas

/-!
一张预先放三点的读数表。对每个圆盘只算一次缺一个次数的系数，
就可以在线性边标签上读第四点。表的定理覆盖整个面，不枚举着色。
-/

namespace Xinghan.Marked.Belt
open Q

structure Web where
  stars : List (Star Nat)
  faces : List (List Nat)
  cups : List Nat
  zipRows : List (List Nat)

structure Lamp where
  labels : List (List Nat)
  dots : List Nat
  lit : List Nat

def blank := fun _ : Nat => 0
def label (l : Lamp) (e : Nat) := l.labels[e]?.getD []
def rows (g : Web) (l : Lamp) := g.zipRows ++ l.dots.map (label l)
def sample (l : Lamp) (i : Nat) := decide (i ∈ l.lit)
def blink (l : Lamp) (e : Nat) := foldX (sample l) (label l e)

def priced (g : Web) (l : Lamp) :=
  (g.cups.map fun i => (bits (coefficient g.cups (rows g l) (raiseAt i blank))).1)
    = g.cups.map (sample l)

/-- Small geometry/degree conditions are checked separately from the expensive coefficient. -/
def audit (g : Web) (l : Lamp) : Bool :=
  decide g.cups.Nodup && decide (l.dots.length = 3) &&
  l.dots.all (fun i => decide (i ∈ edges g.stars)) &&
  (rows g l).all (fun r => r.all fun x => decide (x ∈ g.cups)) &&
  decide (timesUsed g.cups blank + (rows g l).length + 1 = 2*g.cups.length) &&
  fits g.stars (label l) (rows g l) &&
  (edges g.stars).all (fun e => (label l e).all fun x => decide (x ∈ g.cups))

theorem prices_extend {s : List Nat} {ls : List (List Nat)} {v : Nat → Bool}
    (m : s.Nodup) (u : used s ls)
    (d : timesUsed s blank + ls.length + 1 = 2*s.length)
    (h : ∀ i ∈ s, (bits (coefficient s ls (raiseAt i blank))).1 = v i)
    (r : List Nat) (a : ∀ i ∈ r, i ∈ s) :
    (bits (pulse s ls blank r)).1 = foldX v r := by
  induction r with
  | nil => rw [pulse_zero]; rfl
  | cons x r ih =>
    have b := a x List.mem_cons_self
    have g : degreeZero s ls (raiseAt x blank) := by
      rw [degreeZero,uses_raised s m b]
      omega
    rw [show x::r = [x] ++ r from rfl,pulse_add,qbits]
    simp only [pulse_dot m ls blank b,closed_coefficient s m ls u _ g,h x b,
      ih (fun i t => a i (List.mem_cons_of_mem _ t))]
    rfl

theorem succeed {g : Web} {l : Lamp} (v : audit g l = true) (p : priced g l)
    {i j : Nat} (a : i ∈ edges g.stars) (b : j ∈ edges g.stars)
    (e : blink l i ≠ blink l j) :
    portResult g.cups (rows g l) blank g.stars (label l) i j := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
  obtain ⟨⟨⟨⟨⟨⟨m,_⟩,_⟩,u⟩,d⟩,fit⟩,x⟩ := v
  apply realize_port fit a b
  have y := x i a
  have z := x j b
  have q := prices_extend m u d (List.map_inj_left.mp p)
  have all : ∀ k ∈ label l i ++ label l j, k ∈ g.cups :=
    fun k t => (List.mem_append.mp t).elim (y k) (z k)
  refine ⟨m,?_,?_,(bit_ne (pulse_bit m u blank all)).mp ?_⟩
  · intro r h
    rcases List.mem_cons.mp h with rfl|h
    · exact all
    exact u _ h
  · rw [degreeZero,List.length_cons]; omega
  rw [pulse_add]
  intro h
  apply e
  rw [blink,blink,← q _ y,← q _ z,(add_eq_dark _ _).mp h]

def full (g : Web) (lights : List Lamp) :=
  g.faces.all fun r => (r.all fun i => decide (i ∈ edges g.stars)) &&
    decide (r.map (address lights blink)).Nodup

def coverage (g : Web) (lights : List Lamp) :=
  ∀ r ∈ g.faces, ∀ i ∈ r, ∀ j ∈ r, i ≠ j →
    ∃ l ∈ lights, portResult g.cups (rows g l) blank g.stars (label l) i j

theorem all_ports {g : Web} {lights : List Lamp} (f : full g lights = true)
    (h : lights.all (audit g) = true) (p : ∀ l ∈ lights, priced g l) :
    coverage g lights := by
  intro r t i a j b no
  have v := List.all_eq_true.mp f r t
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at v
  have neq : address lights blink i ≠ address lights blink j := by
    obtain ⟨x,ax,ex⟩ := List.getElem_of_mem a
    obtain ⟨y,ay,ey⟩ := List.getElem_of_mem b
    have hx : x < (r.map (address lights blink)).length := by simpa using ax
    have hy : y < (r.map (address lights blink)).length := by simpa using ay
    have w := (v.2.getElem_inj (hi:=hx) (hj:=hy)).mp
    rw [List.getElem_map,List.getElem_map,ex,ey] at w
    intro q
    have z := w q
    subst y
    exact no (ex.symm.trans ey)
  obtain ⟨l,k,z⟩ := different_lamp neq
  exact ⟨l,k,succeed (List.all_eq_true.mp h _ k) (p _ k) (v.1 i a) (v.1 j b) z⟩

end Xinghan.Marked.Belt
