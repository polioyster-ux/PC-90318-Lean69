import SixTypes
namespace PC90318.Graph
open Walsh
variable {α : Type} {G : Graph α} [DecidableEq α] {x a b : α} {U V W Q : List α}

structure Group6 (G : Graph α) (x a b : α) (L : List α) (pureG : Bool) : Prop where
  sub : L ⊆ G.missA x a
  nd : L.Nodup
  pureCol : ∀ c ∈ L, G.hits (G.block x b) c = 0 ↔ pureG = true
  same : ∀ c ∈ L, ∀ t ∈ L, ∀ y ∈ G.block x b, G.adj y c = G.adj y t
  rows : ∀ i ∈ G.inactive x, total L (fun c => (G.adj i c).toNat) % 2 = 1
  even : pureG = false → L.length % 2 = 0

def Split6 (M U V W Q : List α) :=
  ∀ f : α → Nat, total M f = total U f + total V f + total W f + total Q f

namespace Ten
variable (p : G.Ten x a b)
include p

theorem sideOdd {i} (m : i ∈ G.inactive x) :
    ip (G.missA x a) (G.adj i) (mix G.adj (G.block x b)) = 1 := by
  rw [symIP,mixIP,totalEq (g := fun _ => 1) (by intro j n;rw [symIP,p.cross m n]),
    constantSum,Nat.mul_one,G.blockOdd p.flat x b p.hb]

theorem diffZero {i u} (m : i ∈ G.inactive x) (h : Diff G x b u) :
    ip (G.missA x a) (G.adj i) u = 0 := by
  obtain ⟨y,my,z,mz,rfl⟩ := h
  unfold plus;rw [symIP,ipAdd,symIP,p.cross m my,symIP _ (G.adj z),p.cross m mz]

theorem groups : ∃ U V W Q,
    Group6 G x a b U false ∧ Group6 G x a b V false ∧ Group6 G x a b W false ∧
    Group6 G x a b Q true ∧ Split6 (G.missA x a) U V W Q := by
  obtain ⟨d,e,hd,he,same⟩ := p.types
  obtain ⟨q,mq,z,t⟩ := G.pureExistsPair p.flat p.conn p.odd p.toPair67
  have mq' : q ∈ G.missA x a := List.mem_filter.mpr ⟨mq,decide_eq_true z⟩
  let M := G.missA x a
  let B := G.block x b
  let L := fun (s r : Bool) => M.filter (fun c => (d c == s) && (e c == r))
  have sub (s r) : L s r ⊆ M := List.filter_sublist.subset
  have bits {c s r} (m : c ∈ L s r) : d c = s ∧ e c = r := by simpa using (List.mem_filter.mp m).2
  have split : Split6 M (L true false) (L false true) (L true true) (L false false) := by
    intro f;unfold L;rw [sumFiltered,sumFiltered,sumFiltered,sumFiltered,← total_add,← total_add,← total_add]
    apply totalEq;intro c _;cases d c <;> cases e c <;> simp
  have null (c) (off : G.hits B c = 0) (f) (hf : Diff G x b f) : f c = false := by
    obtain ⟨y,my,w,mw,rfl⟩ := hf
    have u (i) (mi : i ∈ B) := Bool.eq_false_iff.mpr (fun k => Nat.ne_of_gt (G.hitsPos.mpr ⟨i,mi,k⟩) off)
    simp [plus,u y my,u w mw]
  have pureCol {c s r} (m : c ∈ L s r) : G.hits B c = 0 ↔ (!s && !r) = true := by
    constructor
    · intro off;rw [← (bits m).1,← (bits m).2,null c off d hd,null c off e he];rfl
    intro h;simp at h
    have eq := same c (sub s r m) q mq' (by rw [(bits m).1,h.1,null q t d hd]) (by rw [(bits m).2,h.2,null q t e he])
    rw [← t];apply totalEq;intro y my;rw [eq y my]
  have side {c s r} (m : c ∈ L s r) : mix G.adj B c = (s || r) := by
    have u := mixEval G.adj B c
    change _ = G.hits B c % 2 at u
    by_cases v : G.hits B c = 0
    · have h := (pureCol m).mp v;simp at h;simpa [v,h] using u
    have k := G.oddHit p.flat p.hb (G.memExt.mp (List.mem_filter.mp (sub s r m)).1) (Nat.pos_of_ne_zero v)
    rw [k] at u
    have h := mt (pureCol m).mpr v
    cases s <;> cases r <;> simp at h u ⊢ <;> assumption 
  have red (f : Vec α) (a b : Bool) (g : Vec α) (k : Bool) (eq : ∀ c ∈ L a b, g c = k) :
      total (L a b) (fun c => (f c && g c).toNat) =
        if k then total (L a b) (fun c => (f c).toNat) else 0 := by
    cases k <;> simp
    · rw [totalEq (g := fun _ => 0) (by intro c m;simp [eq c m]),constantSum,Nat.mul_zero]
    apply totalEq;intro c m;simp [eq c m]
  have simpD (f : Vec α) : ip M f d = (total (L true false) (fun c => (f c).toNat) +
      total (L true true) (fun c => (f c).toNat)) % 2 := by
    rw [ip,split,red f true false d true (fun _ m => (bits m).1),red f false true d false (fun _ m => (bits m).1),
      red f true true d true (fun _ m => (bits m).1),red f false false d false (fun _ m => (bits m).1)];simp
  have simpE (f : Vec α) : ip M f e = (total (L false true) (fun c => (f c).toNat) +
      total (L true true) (fun c => (f c).toNat)) % 2 := by
    rw [ip,split,red f true false e false (fun _ m => (bits m).2),red f false true e true (fun _ m => (bits m).2),
      red f true true e true (fun _ m => (bits m).2),red f false false e false (fun _ m => (bits m).2)];simp
  have part (s r) : Group6 G x a b (L s r) (!s && !r) := by
    refine ⟨sub s r,p.nd.sublist List.filter_sublist,fun _ m => pureCol m,?_,?_,?_⟩
    · intro c m v n;exact same c (sub s r m) v (sub s r n)
        ((bits m).1.trans (bits n).1.symm) ((bits m).2.trans (bits n).2.symm)
    · intro i mi
      have u : ip M (G.adj i) (mix G.adj B) = 1 := p.sideOdd mi
      rw [ip,split,red _ true false _ true (fun _ m => side m),red _ false true _ true (fun _ m => side m),
        red _ true true _ true (fun _ m => side m),red _ false false _ false (fun _ m => side m)] at u
      simp only [if_true,Bool.false_eq_true,if_false,Nat.add_zero] at u
      have v : ip M (G.adj i) d = 0 := p.diffZero mi hd
      have w : ip M (G.adj i) e = 0 := p.diffZero mi he
      have z : ip M (G.adj i) (G.adj i) = 0 := by simpa using p.gram mi mi
      rw [simpD] at v;rw [simpE] at w
      simp only [ip,Bool.and_self] at z;rw [split] at z
      cases s <;> cases r <;> omega
    intro ne
    have v : ip M (fun _ => true) d = 0 := by simpa [ip] using p.ort hd hd
    have w : ip M (fun _ => true) e = 0 := by simpa [ip] using p.ort he he
    have u : ip M d e = 0 := p.ort hd he
    rw [simpD] at v;rw [simpE] at w u
    rw [totalEq (L := L false true) (g := fun _ => 0) (by intro c m;simp [(bits m).1]),
      totalEq (L := L true true) (g := fun _ => 1) (by intro c m;simp [(bits m).1])] at u
    simp [constantSum] at u v w
    cases s <;> cases r <;> simp at ne <;> omega
  exact ⟨_,_,_,_,part true false,part false true,part true true,part false false,split⟩
end Ten
end PC90318.Graph

