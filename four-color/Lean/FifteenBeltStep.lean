import FifteenLamp

/-!
一张新圆盘 X 接两条旧线 u,v。放在旧位置的第四点读数不变，
点放在 X 上正好读 u+v。u 与 v 可以有公共种子。
这里把三个预置的点因子也放在旧乘积里。
-/

namespace Xinghan.Marked.Belt
open Q

abbrev Sheet := List Nat
abbrev Stack := List Sheet

def hit (s : Sheet) (r : Stack) (a : Sheet) := (bits (pulse s r blank a)).1

theorem hit_add (s : Sheet) (r : Stack) (a b : Sheet) :
    hit s r (a++b) = (hit s r a ^^ hit s r b) := by
  simp only [hit,pulse_add,qbits]

theorem hit_nil (s : Sheet) (r : Stack) : hit s r [] = false := by
  rw [hit,pulse_zero]; rfl

variable {x : Nat} {s a u v : Sheet} {r : Stack}

theorem old_formula (hx : x ∉ s) (hr : used s r)
    (arms : used s [u,v]) (e : a ⊆ s) :
    pulse (x::s) (surround x [u,v] r) blank a = pulse s r blank a := by
  have move (c : Nat → P) (t : P) :
      gates (a::surround x [u,v] r) (put x t c) =
      gates (a::r) c * exposed t [u,v] c := by
    rw [gates,wire_off _ (fun m => hx (e m)),surround_show hx hr arms,gates,massoc]
  rw [pulse,pulse,doubled,doubled,read,read_factor]
  have tag : cupShift blank x = .a := rfl
  simp only [move,step_scale,tag,exposed,mul1,two_exposed]

theorem new_formula (hx : x ∉ s) (hr : used s r) (arms : used s [u,v]) :
    pulse (x::s) (surround x [u,v] r) blank [x] = pulse s r blank (u++v) := by
  have ok : used s ([]::[u,v]) := by
    intro l m
    rcases List.mem_cons.mp m with rfl|m
    · simp
    exact arms l m
  change doubled (x::s) (surround x [[],u,v] r) blank = doubled s ((u++v)::r) blank
  rw [doubled,doubled,read,read_factor]
  have tag : cupShift blank x = .a := rfl
  congr 1
  funext c
  simp only [surround_show hx hr ok,step_scale,tag,exposed,mul1,three_exposed]
  rw [gates,wire_join,wire,zero_add,prodQ]

/-- Substitution on every linear form in a common extension. -/
theorem chart_step (hx : x ∉ s) (hr : used s r)
    (arms : used s [u,v]) (e : a ⊆ s) :
    hit (x::s) (surround x [u,v] r) a = hit s r a ∧
    hit (x::s) (surround x [u,v] r) [x] = (hit s r u ^^ hit s r v) := by
  constructor
  · rw [hit,old_formula hx hr arms e,hit]
  rw [hit,new_formula hx hr arms,← hit_add]; rfl

abbrev Sector := Fin 4

def U : Sheet := [0]
def V : Sheet := [1,2]
def D : Sheet := [0,3]
def S : Sheet := [1]
def zips : Stack := [[0,1],V,D,[0,1,2,3]]

def marks (p : Bool) (b : Sector) : Stack :=
  match b.val with
  | 0 => if p then [U,[0,1],V] else [U,V,V]
  | 1 => [U,[0,1],V]
  | 2 => [U,U,[0,1]]
  | _ => [U,V,S]

def disks : Nat → Sheet
  | 0 => [0,1,2,3]
  | t+1 => (t+4)::disks t

def bands (p : Bool) (b : Sector) : Nat → Stack
  | 0 => zips ++ marks p b
  | t+1 => surround (t+4) [U,V] (bands p b t)

def ray (p : Bool) (b : Sector) (n : Nat) := hit (disks n) (bands p b n)

theorem disks_bd {n i : Nat} : i ∈ disks n ↔ i < n+4 := by
  induction n with
  | zero => simp [disks]; omega
  | succ k ih => rw [disks,List.mem_cons,ih]; omega

theorem fresh (n : Nat) : n+4 ∉ disks n := by rw [disks_bd]; omega

theorem disks_simple (n : Nat) : (disks n).Nodup := by
  induction n with
  | zero => decide
  | succ k ih => exact List.nodup_cons.mpr ⟨fresh _,ih⟩

theorem widen {l : Sheet} {n k : Nat} (m : l ⊆ disks n) (t : n ≤ k) : l ⊆ disks k := by
  intro i a
  have h := disks_bd.mp (m a)
  rw [disks_bd]; omega

theorem two_arms (n : Nat) : used (disks n) [U,V] := by
  have h : ∀ l ∈ [U,V], ∀ i ∈ l, i ∈ disks 0 := by decide
  exact fun l u i v => widen (n:=0) (fun {j} e => h l u j e) (Nat.zero_le n) v

theorem band_used (p : Bool) (b : Sector) (n : Nat) : used (disks n) (bands p b n) := by
  induction n with
  | zero =>
    have r : ∀ f : Bool, ∀ i : Sector, ∀ l ∈ bands f i 0, ∀ j ∈ l, j ∈ disks 0 := by decide
    exact r p b
  | succ k ih => exact surround_used ih (two_arms _)

theorem grade (p : Bool) (b : Sector) (n : Nat) :
    timesUsed (disks n) blank + (bands p b n).length + 1 = 2*(disks n).length := by
  induction n with
  | zero =>
    have h : ∀ a : Bool, ∀ i : Sector, (bands a i 0).length = 7 := by decide
    rw [h]; rfl
  | succ k ih =>
    rw [disks,timesUsed,bands,surround,List.length_append,List.length_map,
      show blank (k+4) = 0 from rfl,show [U,V].length = 2 from rfl,List.length_cons]
    omega

theorem ray_old (p : Bool) (b : Sector) {n k : Nat} (m : n ≤ k) (h : a ⊆ disks n) :
    ray p b k a = ray p b n a := by
  induction k with
  | zero => rw [show n = 0 by omega]
  | succ k ih =>
    by_cases w : n = k+1
    · rw [w]
    have t : n ≤ k := by omega
    exact (chart_step (fresh k) (band_used p b k) (two_arms k) (widen h t)).1.trans (ih t)

theorem ray_new (p : Bool) (b : Sector) (n : Nat) :
    ray p b (n+1) [n+4] = (ray p b n U ^^ ray p b n V) :=
  (chart_step (fresh n) (band_used p b n) (two_arms n) (a:=[]) (by simp)).2

end Xinghan.Marked.Belt
