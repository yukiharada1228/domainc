// The random walk shared with the TS (app/src/walk.ts) and Go apps:
// mulberry32 (32-bit integer arithmetic), one seed, eight draws per step in a
// fixed order.
use crate::reservation::{BigInt, Command};

pub const SEED: u32 = 20261221;
pub const WALKS: usize = 200;
pub const STEPS: usize = 60;
pub const KINDS: [&str; 12] = ["addItem", "restock", "hold", "hold", "hold", "confirm", "confirm", "cancel", "expire", "fulfill", "fulfill", "tick"];
const QTY: [i64; 4] = [0, 1, 2, 5];
const TTL: [i64; 3] = [0, 1, 3];
const STOCK: [i64; 3] = [0, 4, 10];

/// mulberry32.
pub struct Rng(pub u32);
impl Rng {
    pub fn next(&mut self, k: u32) -> u32 {
        self.0 = self.0.wrapping_add(0x6d2b79f5);
        let mut t = self.0;
        t = (t ^ (t >> 15)).wrapping_mul(1 | t);
        t = (t.wrapping_add((t ^ (t >> 7)).wrapping_mul(61 | t))) ^ t;
        (t ^ (t >> 14)) % k
    }
}

/// One step's draws, in trace order.
pub struct Draw { pub kind: &'static str, pub sku: i64, pub id: i64, pub who: i64, pub qty: i64, pub ttl: i64, pub stock: i64, pub n: i64 }

pub fn draw(r: &mut Rng) -> Draw {
    let sku = r.next(3) as i64;
    let id = r.next(6) as i64;
    let who = r.next(3) as i64;
    let qty = QTY[r.next(QTY.len() as u32) as usize];
    let ttl = TTL[r.next(TTL.len() as u32) as usize];
    let stock = STOCK[r.next(STOCK.len() as u32) as usize];
    let n = r.next(3) as i64;
    let kind = KINDS[r.next(KINDS.len() as u32) as usize];
    Draw { kind, sku, id, who, qty, ttl, stock, n }
}

impl Draw {
    pub fn command(&self) -> Command {
        let b = BigInt::from_i64;
        match self.kind {
            "addItem" => Command::AddItem { sku: b(self.sku), stock: b(self.stock) },
            "restock" => Command::Restock { sku: b(self.sku), qty: b(self.qty) },
            "hold" => Command::Hold { id: b(self.id), sku: b(self.sku), customer: b(self.who), qty: b(self.qty), ttl: b(self.ttl) },
            "confirm" => Command::Confirm { id: b(self.id) },
            "cancel" => Command::Cancel { id: b(self.id) },
            "expire" => Command::Expire { id: b(self.id) },
            "fulfill" => Command::Fulfill { id: b(self.id) },
            _ => Command::Tick { n: b(self.n) },
        }
    }
}
