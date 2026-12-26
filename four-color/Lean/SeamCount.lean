import Boundary
import Sieve

/-!
# 两片图沿公共顶点的精确计数

作用域包含孤立顶点，域外统一写入默认色。各表记录有名颜色，所以只有公共
顶点逐点同色的两项才拼接。外边界可以取右片中的任意顶点集，包括接缝。
-/

namespace Xinghan.SeamCount

open Xinghan.Boundary (Color Proper Join)
open Xinghan.Sieve (restrictTo count)
open Classical

variable {V X Y : Type}

structure Piece (V : Type) where
  scope : V → Prop
  edge : V → V → Prop
  inside : ∀ x y, edge x y → scope x ∧ scope y

def join (p r : Piece V) : Piece V where
  scope x := p.scope x ∨ r.scope x
  edge := Join p.edge r.edge
  inside x y e := e.elim
    (fun h => ⟨.inl (p.inside x y h).1,.inl (p.inside x y h).2⟩)
    (fun h => ⟨.inr (r.inside x y h).1,.inr (r.inside x y h).2⟩)

def blank : Color := (false,false)

def Valid (p : Piece V) (c : V → Color) : Prop :=
  Proper p.edge c ∧ ∀ v, ¬ p.scope v → c v = blank

structure Table (p : Piece V) (xs : List (V → Color)) : Prop where
  nodup : xs.Nodup
  exact_mem : ∀ c, c ∈ xs ↔ Valid p c

def Seam (p r : Piece V) (B : V → Prop) : Prop :=
  ∀ x, B x ↔ p.scope x ∧ r.scope x

noncomputable def read (B : V → Prop) (c : V → Color) (x : V) : Color :=
  if B x then c x else blank

noncomputable def merge (p : Piece V) (c d : V → Color) (x : V) : Color :=
  if p.scope x then c x else d x

noncomputable def pin (xs : List (V → Color)) (B : V → Prop) (a : V → Color) :=
  restrictTo xs (fun c => read B c = a)

noncomputable def profile (xs : List (V → Color)) (B : V → Prop) (a : V → Color) : Nat :=
  count xs (fun c => read B c = a)

variable {p r : Piece V} {c d w a q : V → Color} {B H O : V → Prop}
  {ls rs us ks : List (V → Color)}

theorem read_eq (B : V → Prop) (c d : V → Color) :
    read B c = read B d ↔ ∀ x, B x → c x = d x := by
  constructor
  · intro eq x hx
    simpa [read,hx] using congrFun eq x
  · intro h
    funext x
    by_cases hx : B x
    · simp [read,hx,h x hx]
    · simp [read,hx]

theorem read_inside (sub : ∀ x, B x → H x) (c : V → Color) :
    read B (read H c) = read B c :=
  (read_eq _ _ _).mpr (fun x hx => ite_eq_left (sub x hx))

theorem split_valid (hw : Valid (join p r) w) :
    Valid p (read p.scope w) ∧ Valid r (read r.scope w) := by
  refine ⟨⟨?_,fun _ h => ite_eq_right h⟩,⟨?_,fun _ h => ite_eq_right h⟩⟩
  · intro x y e
    obtain ⟨hx,hy⟩ := p.inside x y e
    simpa [read,hx,hy] using hw.1 x y (.inl e)
  · intro x y e
    obtain ⟨hx,hy⟩ := r.inside x y e
    simpa [read,hx,hy] using hw.1 x y (.inr e)

theorem merge_split (hw : Valid (join p r) w) :
    merge p (read p.scope w) (read r.scope w) = w := by
  funext x
  by_cases l : p.scope x
  · simp [merge,read,l]
  by_cases h : r.scope x
  · simp [merge,read,l,h]
  have off := hw.2 x (fun e => e.elim l h)
  simp [merge,read,l,h,off]

theorem split_merge (s : Seam p r B) (hc : Valid p c) (hd : Valid r d)
    (eq : read B c = read B d) :
    Valid (join p r) (merge p c d) ∧
      read p.scope (merge p c d) = c ∧ read r.scope (merge p c d) = d := by
  have left (x : V) (hx : p.scope x) : merge p c d x = c x := ite_eq_left hx
  have right (x : V) (hx : r.scope x) : merge p c d x = d x := by
    by_cases h : p.scope x
    · exact (left x h).trans ((read_eq _ _ _).mp eq x ((s x).mpr ⟨h,hx⟩))
    · exact ite_eq_right h
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x y e
    rcases e with h|h
    · obtain ⟨hx,hy⟩ := p.inside x y h
      rw [left x hx,left y hy]
      exact hc.1 x y h
    · obtain ⟨hx,hy⟩ := r.inside x y h
      rw [right x hx,right y hy]
      exact hd.1 x y h
  · intro x off
    exact (ite_eq_right (fun h => off (.inl h))).trans (hd.2 x (fun h => off (.inr h)))
  · funext x
    by_cases hx : p.scope x
    · exact (ite_eq_left hx).trans (left x hx)
    · exact (ite_eq_right hx).trans (hc.2 x hx).symm
  · funext x
    by_cases hx : r.scope x
    · exact (ite_eq_left hx).trans (right x hx)
    · exact (ite_eq_right hx).trans (hd.2 x hx).symm

/-- 两张合法着色同读数时，合成的合法着色存在且唯一。 -/
theorem glue_unique (s : Seam p r B) (hc : Valid p c) (hd : Valid r d)
    (eq : read B c = read B d) :
    ∃ w, (Valid (join p r) w ∧ read p.scope w = c ∧ read r.scope w = d) ∧
      ∀ u, Valid (join p r) u → read p.scope u = c → read r.scope u = d → u = w := by
  refine ⟨_,split_merge s hc hd eq,?_⟩
  intro u hu h k
  rw [← h,← k,merge_split hu]

/-! ## 有限表的分组和配对 -/

theorem mem_pin : c ∈ pin ls B a ↔ c ∈ ls ∧ read B c = a := by
  simp [pin,restrictTo]

theorem nd_pin (nd : ls.Nodup) (B : V → Prop) (a : V → Color) :
    (pin ls B a).Nodup := nd.filter _

theorem size_eq {xs ys : List X} (nx : xs.Nodup) (ny : ys.Nodup)
    (eq : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.length = ys.length :=
  Nat.le_antisymm (nx.length_le_of_subset (fun {x} m => (eq x).mp m))
    (ny.length_le_of_subset (fun {x} m => (eq x).mpr m))

theorem partition (nd : ls.Nodup) (B : V → Prop) (nk : ks.Nodup)
    (cover : ∀ c ∈ ls, read B c ∈ ks) :
    ls.length = (ks.map (profile ls B)).sum := by
  have uniq : (ks.flatMap (pin ls B)).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun a _ => nd_pin nd B a,?_⟩
    apply nk.imp
    intro a b ne c hc d hd e
    subst d
    exact ne ((mem_pin.mp hc).2.symm.trans (mem_pin.mp hd).2)
  have eq (c) : c ∈ ls ↔ c ∈ ks.flatMap (pin ls B) := by
    constructor
    · intro h
      exact List.mem_flatMap.mpr ⟨_,cover c h,mem_pin.mpr ⟨h,rfl⟩⟩
    · intro h
      obtain ⟨_,_,m⟩ := List.mem_flatMap.mp h
      exact (mem_pin.mp m).1
  rw [size_eq nd uniq eq]
  clear cover nk eq uniq
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons]
    rfl

def pairs (xs : List X) (ys : List Y) : List (X × Y) :=
  xs.flatMap (fun x => ys.map (Prod.mk x))

theorem mem_pairs {x : X} {y : Y} {xs : List X} {ys : List Y} :
    (x,y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [pairs]

theorem pairs_length (xs : List X) (ys : List Y) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    unfold pairs at *
    simp [ih,Nat.succ_mul,Nat.add_comm]

theorem nd_pairs {xs : List X} {ys : List Y} (nx : xs.Nodup) (ny : ys.Nodup) :
    (pairs xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    apply List.pairwise_map.mpr
    exact ny.imp (fun ne eq => ne (congrArg Prod.snd eq))
  · apply nx.imp
    intro x y ne u hu v hv eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact ne (congrArg Prod.fst eq)

/-! ## 拼接后的计数公式 -/

/-- 固定公共读数和右侧外部读数后，整图清单与两张局部清单的直积双射。 -/
theorem fiber_product (s : Seam p r B) (outer : ∀ x, O x → r.scope x)
    (hl : Table p ls) (hr : Table r rs) (hu : Table (join p r) us) (q a : V → Color) :
    profile (pin us O q) B a = profile ls B a * profile (pin rs O q) B a := by
  let block := pin (pin us O q) B a
  let split := fun u => (read p.scope u,read r.scope u)
  have left (x) (h : B x) := ((s x).mp h).1
  have right (x) (h : B x) := ((s x).mp h).2
  have valid (u) (h : u ∈ block) : Valid (join p r) u :=
    (hu.exact_mem u).mp (mem_pin.mp (mem_pin.mp h).1).1
  have nd : (block.map split).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (nd_pin (nd_pin hu.nodup O q) B a)
    intro u v m n ne eq
    apply ne
    have l : read p.scope u = read p.scope v := congrArg Prod.fst eq
    have k : read r.scope u = read r.scope v := congrArg Prod.snd eq
    have glue := merge_split (valid u m)
    rw [l,k,merge_split (valid v n)] at glue
    exact glue.symm
  have eq (z) : z ∈ block.map split ↔ z ∈ pairs (pin ls B a) (pin (pin rs O q) B a) := by
    obtain ⟨c,d⟩ := z
    rw [mem_pairs]
    constructor
    · intro h
      obtain ⟨u,m,e⟩ := List.mem_map.mp h
      have vc : read p.scope u = c := congrArg Prod.fst e
      have vd : read r.scope u = d := congrArg Prod.snd e
      subst c d
      obtain ⟨l,k⟩ := split_valid (valid u m)
      obtain ⟨uouter,b⟩ := mem_pin.mp m
      obtain ⟨_,o⟩ := mem_pin.mp uouter
      exact ⟨mem_pin.mpr ⟨(hl.exact_mem _).mpr l,(read_inside left u).trans b⟩,
        mem_pin.mpr ⟨mem_pin.mpr ⟨(hr.exact_mem _).mpr k,(read_inside outer u).trans o⟩,
          (read_inside right u).trans b⟩⟩
    · rintro ⟨m,n⟩
      obtain ⟨lc,ca⟩ := mem_pin.mp m
      obtain ⟨k,da⟩ := mem_pin.mp n
      obtain ⟨rd,dq⟩ := mem_pin.mp k
      obtain ⟨h,hc,hd⟩ := split_merge s ((hl.exact_mem _).mp lc)
        ((hr.exact_mem _).mp rd) (ca.trans da.symm)
      refine List.mem_map.mpr ⟨merge p c d,?_,Prod.ext hc hd⟩
      apply mem_pin.mpr
      refine ⟨mem_pin.mpr ⟨(hu.exact_mem _).mpr h,?_⟩,?_⟩
      · rw [← read_inside outer (merge p c d),hd,dq]
      · rw [← read_inside left (merge p c d),hc,ca]
  have h := size_eq nd (nd_pairs (nd_pin hl.nodup B a)
    (nd_pin (nd_pin hr.nodup O q) B a)) eq
  rw [List.length_map,pairs_length] at h
  exact h

/-- 接缝读数表可额外含有无法实现的项，要求无重复并覆盖整图出现的读数。 -/
theorem contract_pinned (s : Seam p r B) (outer : ∀ x, O x → r.scope x)
    (hl : Table p ls) (hr : Table r rs) (hu : Table (join p r) us)
    (nk : ks.Nodup) (cover : ∀ w ∈ us, read B w ∈ ks) (q : V → Color) :
    profile us O q = (ks.map (fun a => profile ls B a * profile (pin rs O q) B a)).sum := by
  change (pin us O q).length = _
  rw [partition (nd_pin hu.nodup O q) B nk (fun w m => cover w (mem_pin.mp m).1)]
  exact congrArg List.sum (List.map_congr_left (fun a _ => fiber_product s outer hl hr hu q a))

theorem pin_empty (xs : List (V → Color)) :
    pin xs (fun _ => False) (fun _ => blank) = xs := by
  apply List.filter_eq_self.mpr
  intro c _
  apply decide_eq_true
  funext v
  exact ite_eq_right id

/-- 整图有名着色总数等于各接缝读数下两侧着色数乘积之和。 -/
theorem contract (s : Seam p r B)
    (hl : Table p ls) (hr : Table r rs) (hu : Table (join p r) us)
    (nk : ks.Nodup) (cover : ∀ w ∈ us, read B w ∈ ks) :
    us.length = (ks.map (fun a => profile ls B a * profile rs B a)).sum := by
  have h := contract_pinned (O := fun _ => False) s (fun _ e => e.elim) hl hr hu nk cover
    (fun _ => blank)
  change (pin us (fun _ => False) (fun _ => blank)).length = _ at h
  simpa only [pin_empty] using h

/-! ## 较大边界上的轮廓与局部替换 -/

def Same (ls rs : List (V → Color)) (H : V → Prop) : Prop :=
  ∀ q, profile ls H q = profile rs H q

theorem distinct_list (xs : List X) : ∃ ys : List X, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨[],by simp,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,n,h⟩ := ih
    by_cases m : x ∈ ys
    · refine ⟨ys,n,fun y => ⟨fun hy => List.mem_cons_of_mem _ ((h y).mp hy),?_⟩⟩
      intro hy
      rcases List.mem_cons.mp hy with rfl|t
      · exact m
      · exact (h y).mpr t
    · exact ⟨x :: ys,List.nodup_cons.mpr ⟨m,n⟩,fun y => by simp [h]⟩

theorem common_keys (ls rs : List (V → Color)) (B : V → Prop) :
    ∃ ks : List (V → Color), ks.Nodup ∧
      (∀ c ∈ ls, read B c ∈ ks) ∧ (∀ c ∈ rs, read B c ∈ ks) := by
  obtain ⟨ks,nd,h⟩ := distinct_list ((ls ++ rs).map (read B))
  exact ⟨ks,nd,fun c m => (h _).mpr (List.mem_map.mpr ⟨c,List.mem_append.mpr (.inl m),rfl⟩),
    fun c m => (h _).mpr (List.mem_map.mpr ⟨c,List.mem_append.mpr (.inr m),rfl⟩)⟩

/-- 仅凭两张独立清单即可得到整图清单。 -/
theorem join_table (s : Seam p r B) (hl : Table p ls) (hr : Table r rs) :
    ∃ us, Table (join p r) us := by
  let ok := fun z : (V → Color) × (V → Color) => read B z.1 = read B z.2
  let mix := fun z : (V → Color) × (V → Color) => merge p z.1 z.2
  obtain ⟨us,nd,eq⟩ := distinct_list ((restrictTo (pairs ls rs) ok).map mix)
  refine ⟨us,nd,?_⟩
  intro w
  rw [eq,List.mem_map]
  constructor
  · rintro ⟨⟨c,d⟩,m,rfl⟩
    obtain ⟨k,h⟩ := List.mem_filter.mp m
    obtain ⟨l,t⟩ := mem_pairs.mp k
    exact (split_merge s ((hl.exact_mem _).mp l) ((hr.exact_mem _).mp t)
      (of_decide_eq_true h)).1
  · intro h
    obtain ⟨l,t⟩ := split_valid h
    refine ⟨(read p.scope w,read r.scope w),List.mem_filter.mpr ⟨?_,?_⟩,merge_split h⟩
    · exact mem_pairs.mpr ⟨(hl.exact_mem _).mpr l,(hr.exact_mem _).mpr t⟩
    · apply decide_eq_true
      exact (read_inside (fun x m => ((s x).mp m).1) w).trans
        (read_inside (fun x m => ((s x).mp m).2) w).symm

theorem contract_exists (s : Seam p r B) (hl : Table p ls) (hr : Table r rs) :
    ∃ us ks : List (V → Color), Table (join p r) us ∧ ks.Nodup ∧
      (∀ c ∈ ls, read B c ∈ ks) ∧ (∀ d ∈ rs, read B d ∈ ks) ∧
      us.length = (ks.map (fun a => profile ls B a * profile rs B a)).sum := by
  obtain ⟨us,hu⟩ := join_table s hl hr
  obtain ⟨ks,n,l,k⟩ := common_keys ls rs B
  refine ⟨us,ks,hu,n,l,k,contract s hl hr hu n ?_⟩
  intro w m
  have h := l _ ((hl.exact_mem _).mpr (split_valid ((hu.exact_mem _).mp m)).1)
  rwa [read_inside (fun x b => ((s x).mp b).1)] at h

theorem marginal (sub : ∀ x, B x → H x) (nl : ls.Nodup) (nk : ks.Nodup)
    (cover : ∀ c ∈ ls, read H c ∈ ks) (q : V → Color) :
    profile ls B q = (ks.map (fun a => if read B a = q then profile ls H a else 0)).sum := by
  change (pin ls B q).length = _
  rw [partition (nd_pin nl B q) H nk (fun c m => cover c (mem_pin.mp m).1)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have agree (c : V → Color) (eq : read H c = a) : read B c = read B a :=
    (read_inside sub c).symm.trans (congrArg (read B) eq)
  by_cases h : read B a = q
  · rw [ite_eq_left h]
    apply size_eq (nd_pin (nd_pin nl B q) H a) (nd_pin nl H a)
    intro c
    rw [mem_pin,mem_pin,mem_pin]
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,(agree c e.2).trans h⟩,e.2⟩⟩
  · rw [ite_eq_right h]
    apply Sieve.count_none
    intro c m eq
    exact h ((agree c eq).symm.trans (mem_pin.mp m).2)

theorem narrow (sub : ∀ x, B x → H x) (nl : ls.Nodup) (nr : rs.Nodup)
    (same : Same ls rs H) : Same ls rs B := by
  obtain ⟨ks,n,l,k⟩ := common_keys ls rs H
  intro q
  rw [marginal sub nl n l q,marginal sub nr n k q]
  rw [funext same]

variable {p' : Piece V} {ls' us' : List (V → Color)}

/-- 换掉左片。两份内部顶点集可以不同，只须与右片有同一接缝。
    记录区 H 可以严格包含接缝 B，外部每种固定读数的重数都保留。 -/
theorem replace_inside (s : Seam p r B) (s' : Seam p' r B)
    (sub : ∀ x, B x → H x) (outer : ∀ x, O x → r.scope x)
    (hl : Table p ls) (hl' : Table p' ls') (hr : Table r rs)
    (hu : Table (join p r) us) (hu' : Table (join p' r) us') (same : Same ls ls' H) :
    Same us us' O := by
  have eq := narrow sub hl.nodup hl'.nodup same
  obtain ⟨ks,n,l,k⟩ := common_keys us us' B
  intro q
  rw [contract_pinned s outer hl hr hu n l q,contract_pinned s' outer hl' hr hu' n k q]
  rw [funext eq]

/-! ## 有限作用域与可替换性的逆向判据 -/

/-- 任意有限支撑允许一份覆盖表，不要求顶点表无重复。 -/
theorem assignments (vs : List V) :
    ∃ xs : List (V → Color), ∀ c, (∀ x, x ∉ vs → c x = blank) → c ∈ xs := by
  induction vs with
  | nil =>
    exact ⟨[fun _ => blank],fun c h => List.mem_singleton.mpr
      (funext (fun x => h x (by simp)))⟩
  | cons v vs ih =>
    obtain ⟨xs,cover⟩ := ih
    let colors : List Color := [(false,false),(false,true),(true,false),(true,true)]
    let set := fun (z : Color × (V → Color)) (x : V) => if x = v then z.1 else z.2 x
    refine ⟨(pairs colors xs).map set,?_⟩
    intro c h
    let d := fun x => if x = v then blank else c x
    have mem : d ∈ xs := by
      apply cover
      intro x m
      by_cases e : x = v
      · simp [d,e]
      · exact (ite_eq_right e).trans (h x (by simp [m,e]))
    refine List.mem_map.mpr ⟨(c v,d),mem_pairs.mpr ⟨Boundary.color_mem _,mem⟩,?_⟩
    funext x
    by_cases e : x = v <;> simp [set,d,e]

theorem table_exists (p : Piece V) (vs : List V) (cover : ∀ x, p.scope x → x ∈ vs) :
    ∃ xs, Table p xs := by
  obtain ⟨xs,all⟩ := assignments vs
  obtain ⟨ys,nd,eq⟩ := distinct_list (restrictTo xs (Valid p))
  refine ⟨ys,nd,?_⟩
  intro c
  rw [eq]
  have mem : Valid p c → c ∈ xs := fun h =>
    all c (fun x off => h.2 x (fun m => off (cover x m)))
  simpa only [restrictTo,List.mem_filter,decide_eq_true_iff] using
    (show c ∈ xs ∧ Valid p c ↔ Valid p c from ⟨And.right,fun h => ⟨mem h,h⟩⟩)

def emptyPiece (H : V → Prop) : Piece V where
  scope := H
  edge _ _ := False
  inside _ _ e := e.elim

theorem join_empty (hl : Table p ls) (sub : ∀ x, H x → p.scope x) :
    Table (join p (emptyPiece H)) ls := by
  refine ⟨hl.nodup,?_⟩
  intro c
  rw [hl.exact_mem]
  constructor
  · intro h
    exact ⟨fun x y e => h.1 x y (e.resolve_right id),
      fun x off => h.2 x (fun m => off (.inl m))⟩
  · intro h
    exact ⟨fun x y e => h.1 x y (.inl e),
      fun x off => h.2 x (fun e => off (e.elim id (sub x)))⟩

/-- 外部可固定右片任意点的有名颜色，只能经由 H 的子集接入。 -/
def SameFutures (p p' : Piece V) (H : V → Prop) : Prop :=
  ∀ (r : Piece V) (B O : V → Prop) (rs us us' : List (V → Color)),
    Seam p r B → Seam p' r B → (∀ x, B x → H x) → (∀ x, O x → r.scope x) →
    Table r rs → Table (join p r) us → Table (join p' r) us' → Same us us' O

/-- 允许固定边界读数时，有限公共接口上的有名计数轮廓是可替换性的充要条件。
    逆向以无边图作环境，直接读出每种接口赋色的重数。 -/
theorem profiles_iff_futures (hl : Table p ls) (hl' : Table p' ls')
    (left : ∀ x, H x → p.scope x) (right : ∀ x, H x → p'.scope x)
    (vs : List V) (finite : ∀ x, H x → x ∈ vs) :
    Same ls ls' H ↔ SameFutures p p' H := by
  constructor
  · intro same r B O rs us us' s s' sub outer hr hu hu'
    exact replace_inside s s' sub outer hl hl' hr hu hu' same
  · intro future
    obtain ⟨rs,hr⟩ := table_exists (emptyPiece H) vs finite
    exact future (emptyPiece H) H H rs ls ls'
      (fun x => ⟨fun m => ⟨left x m,m⟩,And.right⟩)
      (fun x => ⟨fun m => ⟨right x m,m⟩,And.right⟩)
      (fun _ m => m) (fun _ m => m) hr (join_empty hl left) (join_empty hl' right)

end Xinghan.SeamCount
