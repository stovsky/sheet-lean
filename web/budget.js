// The sheet on the page: an invented wedding budget. Quantities may use B1 (guests) and B2 (tables).
export const summary = [
  ['Guests', '114', 'number'],
  ['Tables of ten', '=(B1+9)/10', 'number'],
  ['Sales tax', '8', 'percent'],
  ['Budget', '64000', 'dollars'],
  ['Total', '=SUM(TOTALS)', 'dollars'],
  ['Left to spend', '=B4-B5', 'dollars'],
]
// section: item | price of one | how many
export const sections = `
Venue: Hall|4200|1, Garden for the ceremony|900|1, Cleaning|350|1, Insurance|180|1, Heaters|75|4, Parking attendants|120|3, Coat check|150|1, Tent|1400|1, Security|240|2, Restroom trailer|680|1
Tables: Round tables|14|=B2, Tablecloths|18|=B2, Chairs|6|=B1, Napkins|2|=B1, Plates|2|=B1*2, Glasses|1|=B1*3, Cutlery|3|=B1, Centerpieces|55|=B2, Table numbers|4|=B2, Candles|3|=B2*6
Food: Dinner|58|=B1, Canapés|2|=B1*4, Bread baskets|12|=B2, Children's meals|22|9, Cheese boards|48|=B2/2, Late-night pizza|18|=B1/5, Fruit platters|35|=B2/3, Vendor meals|30|8, Servers|190|=B2/2, Chef|650|1
Dessert: Wedding cake|650|1, Cupcakes|4|=B1/2, Cake stand|45|1, Cake knife|25|1, Macarons|2|=B1, Dessert plates|1|=B1, Coffee|3|=B1, Tea|2|=B1/2, Candy table|260|1, Take-home boxes|1|=B1
Drinks: Champagne|28|=B1/6, Red wine|16|=B1/4, White wine|16|=B1/4, Beer|2|=B1*2, Soft drinks|1|=B1*2, Sparkling water|2|=B2*4, Ice bags|6|=B1/10, Bartenders|220|2, Bar rental|380|1, Cocktail menu|90|1
Flowers: Bouquet|190|1, Bridesmaids' bouquets|85|4, Boutonnieres|14|7, Arch|520|1, Aisle flowers|28|10, Petals|22|3, Flower girl basket|35|1, Corsages|24|4, Vases|6|=B2, Delivery|80|1
Music: Band|2600|1, DJ|700|1, Ceremony strings|480|1, Speakers|210|1, Microphones|35|3, Dance floor|850|1, Lights|390|1, Song license|60|1, Piano tuning|130|1, Sound check|110|1
Photos: Photographer|2400|1, Second photographer|700|1, Video|1500|1, Photo booth|420|1, Prints|1|=B1, Albums|160|3, Drone|250|1, Frames|18|6, Backdrop|95|1, Guest book|40|1
Paper: Invitations|4|=B1/2, Envelopes|1|=B1/2, Stamps|1|=B1, Save the dates|2|=B1/2, Menus|2|=B1, Place cards|1|=B1, Programs|2|=B1, Seating chart|85|1, Signs|25|4, Thank-you cards|2|=B1/2
Clothes: Dress|1800|1, Alterations|320|1, Veil|140|1, Suit|650|1, Shoes|130|2, Bridesmaids' dresses|150|4, Ties|28|6, Hair|180|1, Makeup|160|1, Dry cleaning|45|2
Travel: Shuttle buses|480|=(B1+49)/50, Bridal car|350|1, Hotel suite|280|2, Rooms for family|160|5, Welcome bags|9|=B1/4, Airport pickups|55|3, Taxi vouchers|20|10, Fuel|90|1, Maps|1|=B1/2, Luggage storage|40|1
Extras: Officiant|400|1, License|75|1, Rings|900|2, Favors|3|=B1, Rehearsal dinner|38|16, Gifts for helpers|45|8, Emergency kit|60|1, Umbrellas|12|10, Fireworks|650|1, Tips|900|1
`.trim().split('\n').map((line) => {
  const [name, items] = line.split(/: (.*)/)
  return { name, items: items.split(', ').map((i) => i.split('|')) }
})
