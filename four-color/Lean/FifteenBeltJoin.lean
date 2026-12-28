import FifteenBeltLocal
import FifteenZipped

/-!
按球面上的实际三角面列出带状图，接入既有的 dual 和 ZipPatch。
同一组四盘乘积给出原图全部相邻边，以及插入后两个新顶点的相容读数。
-/

namespace Xinghan.Marked.Belt
open Q Place Xinghan.Ten

def sectors : List Sector := [0,1,2,3]

def caps (n : Nat) (i : Sector) : List (Face Place) :=
  [(north,ring n i,ring n (clockwise i)),(south,ring 0 (clockwise i),ring 0 i)]

def strip (t : Nat) (i : Sector) : List (Face Place) :=
  [(ring (t+1) (clockwise i),ring (t+1) i,ring t i),
   (ring t i,ring t (clockwise i),ring (t+1) (clockwise i))]

def grid (n : Nat) := sectors.flatMap (caps n) ++
  (List.range n).flatMap (fun t => sectors.flatMap (strip t))

theorem size (n : Nat) : (grid n).length = 8*(n+1) := by
  have h (r : List Nat) : (r.flatMap fun t => sectors.flatMap (strip t)).length = 8*r.length := by
    induction r with
    | nil => rfl
    | cons i r ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
        show (sectors.flatMap (strip i)).length = 8 from rfl]
      omega
  rw [grid,List.length_append,h,List.length_range,
    show (sectors.flatMap (caps n)).length = 8 from rfl]
  omega

theorem grid_edges {n : Nat} {a b c : Place} (m : (a,b,c) ∈ grid n) :
    meets n a b ∧ meets n b c ∧ meets n c a := by
  rcases List.mem_append.mp m with m|m
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp m
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact ⟨.inr (.top i),.inl (.along (Nat.le_refl _) i),.inl (.top _)⟩
    exact ⟨.inl (.bottom _),.inr (.along (Nat.zero_le _) i),.inr (.bottom _)⟩
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp m
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp h
  have d := List.mem_range.mp ht
  simp only [strip,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨.inr (.along d _),.inr (.step d (.inl rfl)),.inl (.step d (.inr rfl))⟩
  exact ⟨.inl (.along (Nat.le_of_lt d) _),.inl (.step d (.inl rfl)),.inr (.step d (.inr rfl))⟩

def edgePaint (n : Nat) (b : Sector) (c : Nat → P) (e : Edge Place) :=
  unpack (wire (pair n b e.1 e.2) c)

theorem edgeValue {n : Nat} {b : Sector} {c : Nat → P} (s : List Place)
    (h : live n b c) {x y : Place} (m : meets n x y) :
    exp (edgePaint n b c (key s x y)) = wire (chart n b x) c + wire (chart n b y) c := by
  have t := all_real_edges h m
  rw [pair,wire_join] at t
  unfold key edgePaint
  split
  · simp only [pair,wire_join,exp_unpack t]
  simp only [pair,wire_join,plusQ (wire (chart n b y) c),exp_unpack t]

theorem cycle_sum (a b c : Q) : (a+b)+(b+c)+(c+a) = 0 := by
  rw [← assocQ (a+b) b c,assocQ a b b,doubleQ,add0,plusQ c a,doubleQ]

theorem one_color {n : Nat} {b : Sector} {c : Nat → P} (s : List Place)
    (h : live n b c) : Proper (dual s (grid n)) (edgePaint n b c) := by
  intro v g
  obtain ⟨⟨x,y,z⟩,k,rfl⟩ := List.mem_map.mp g
  obtain ⟨d,e,f⟩ := grid_edges k
  simp only [passes,dualStar,edgeValue s h d,edgeValue s h e,edgeValue s h f,cycle_sum]

theorem populate {E F : Type} [DecidableEq F] {fs : List (Star E)} {out : List (Star F)}
    {u v : E} (p : ZipPatch fs u v out) {col : E → P} (k : Proper fs col)
    (a : exp (col u) + exp (col v) ≠ 0) : ∃ r, Proper out r := by
  let r := fun i => if i = p.z then unpack (exp (col u) + exp (col v)) else col (p.parent i)
  refine ⟨r,fun i m => ?_⟩
  rcases p.port i m with ⟨x,z,b,t⟩|⟨x,z,b,t⟩
  · simp only [passes,r,ite_eq_right x,ite_eq_right z,ite_eq_right b]
    exact k _ t
  simp only [passes,r,ite_eq_left x,ite_eq_right z,ite_eq_right b,exp_unpack a]
  rcases t with ⟨g,d⟩|⟨g,d⟩
  · rw [g,d,assocQ,doubleQ]
  rw [g,d,assocQ,plusQ (exp (col v)),doubleQ]

/-- The witness does not use any preexisting proper coloring. For a conventional
    undirected edge order take s to contain all the vertices of grid n. -/
theorem belt_zip {n : Nat} {x y z : Place} (a : meets n z x) (d : meets n z y)
    (e : x ≠ y) (s : List Place) {F : Type} [DecidableEq F] {out : List (Star F)}
    (patch : ZipPatch (dual s (grid n)) (key s z x) (key s z y) out) :
    (∃ b, LiveFilm (disks n) ((pair n b z x ++ pair n b z y)::bands (phase n 0) b n) blank) ∧
    (∃ c, Proper (dual s (grid n)) c ∧ c (key s z x) ≠ c (key s z y)) ∧
    ∃ r, Proper out r := by
  obtain ⟨w,u,f⟩ := ends a
  obtain ⟨_,v,g⟩ := ends d
  obtain ⟨b,t⟩ := lights_up u v w f g e
  refine ⟨⟨b,t⟩,?_⟩
  obtain ⟨c,j⟩ := nonzero_gates _ _ _ (show doubled (disks n)
    ((pair n b z x ++ pair n b z y)::bands (phase n 0) b n) blank ≠ 0 by
      rw [t.2.2.2]; exact one_nz)
  rw [gates] at j
  have l : live n b c := by
    intro bad
    apply j
    rw [bad,mul0]
  have k := one_color s l
  have good : exp (edgePaint n b c (key s z x)) + exp (edgePaint n b c (key s z y)) ≠ 0 := by
    rw [edgeValue s l a,edgeValue s l d]
    intro bad
    apply j
    rw [wire_join,pair,pair,wire_join,wire_join,bad,zero_mul]
  exact ⟨⟨_,k,fun q => good (by rw [q,doubleQ])⟩,populate patch k good⟩

end Xinghan.Marked.Belt
