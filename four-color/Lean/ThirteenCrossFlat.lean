import ThirteenCrossThree

/-! 只用整数边权的可积性。缩边保留三角形闭合推出可积的性质。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

def skew (W : V → V → Int) := ∀ i j, W i j = -W j i

def closed (G : Graph V) (W : V → V → Int) :=
  ∀ i j k, G.edge i j → G.edge j k → G.edge k i → W i j + W j k + W k i = 0

def triangular (G : Graph V) :=
  ∀ W : V → V → Int, skew W → closed G W → Integrates G.edge W

def acyclic (G : Graph V) :=
  ∀ W : V → V → Int, skew W → Integrates G.edge W

theorem skew.diag (r : skew W) (x : V) : W x x = 0 := by
  have := r x x
  omega

theorem push_closed {f : V → V} (k : skew W) (r : closed H W)
    (h : ∀ i j, G.edge i j → f i ≠ f j → H.edge (f i) (f j)) :
    closed G (fun i j => W (f i) (f j)) := by
  intro i j l ij jl li
  dsimp only
  by_cases a : f i = f j
  · rw [a,k.diag,k (f j) (f l)]
    omega
  by_cases b : f j = f l
  · rw [b,k.diag,k (f i) (f l)]
    omega
  by_cases d : f l = f i
  · rw [d,k.diag,k (f i) (f j)]
    omega
  exact r _ _ _ (h _ _ ij a) (h _ _ jl b) (h _ _ li d)

theorem drop_rename (link : G.edge x y) (k : skew W)
    (existsF : Integrates G.edge (fun i j => W (rename x y i) (rename x y j))) :
    Integrates (image G (rename x y)).edge W := by
  obtain ⟨f,u⟩ := existsF
  have eq : f y = f x := by
    have yx : y ≠ x := by rintro rfl; exact G.irr _ link
    have w := u _ _ link
    dsimp only at w
    rw [rename_at,rename_off yx,k.diag] at w
    omega
  have t (i) : f (rename x y i) = f i := by
    by_cases h : i = x
    · rw [h,rename_at,eq]
    rw [rename_off h]
  refine ⟨f,?_⟩
  rintro _ _ ⟨_,a,b,e,rfl,rfl⟩
  rw [t,t]
  exact u _ _ e

theorem triangular.shrink (fill : triangular G) (xy : G.edge x y) :
    triangular (image G (rename x y)) := by
  intro W k h
  apply drop_rename xy k
  apply fill _ (fun i j => k _ _)
  exact push_closed k h (fun i j t n => ⟨n,i,j,t,rfl,rfl⟩)

theorem acyclic.shrink (s : acyclic G) (xy : G.edge x y) :
    acyclic (image G (rename x y)) :=
  fun _ k => drop_rename xy k (s _ fun _ _ => k _ _)

theorem triangular.restrict (fill : triangular G)
    (cl : ∀ i j, K i → K j → i ≠ j → G.edge i j) (a₀ : K a)
    (ka : ∀ i, K i → A i) (border : ∀ i j, G.edge i j → A i → ¬ A j → K i) :
    triangular (partGraph G A) := by
  let f i := if A i then i else a
  have keep (i) (u : A i) : f i = i := ite_eq_left u
  have lose (i) (u : ¬ A i) : f i = a := ite_eq_right u
  have inc (i j) (e : G.edge i j) (n : f i ≠ f j) :
      (partGraph G A).edge (f i) (f j) := by
    by_cases ai : A i <;> by_cases aj : A j
    · rw [keep i ai,keep j aj]
      exact ⟨e,ai,aj⟩
    · rw [keep i ai,lose j aj] at *
      exact ⟨cl _ _ (border _ _ e ai aj) a₀ n,ai,ka a a₀⟩
    · rw [lose i ai,keep j aj] at *
      exact ⟨cl _ _ a₀ (border _ _ (G.symm e) aj ai) n,ka a a₀,aj⟩
    rw [lose i ai,lose j aj] at n
    exact (n rfl).elim
  intro W k h
  obtain ⟨g,d⟩ := fill _ (fun i j => k (f i) (f j)) (push_closed k h inc)
  refine ⟨g,?_⟩
  rintro i j ⟨ij,ai,aj⟩
  simpa only [keep i ai,keep j aj] using d i j ij

theorem input (fill : TriangleSpan G.edge) : triangular G :=
  fun _ k c => TriangleSpan.exact fill k c

end Xinghan.Joint.Crossing
